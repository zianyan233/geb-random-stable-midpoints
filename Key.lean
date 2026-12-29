import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- The three-switch market. Only mutually acceptable edges are listed.
   Each choice is represented by a predicate on offered edges. -/
namespace StableCube
noncomputable section
inductive Bit where | i | j | k
inductive Mask where | a | b | c | ab | ac | bc | abc
open Bit
abbrev State := Bit → Prop

def allIn (s : State) : Mask → Prop
  | .a => s i
  | .b => s j
  | .c => s k
  | .ab => s i ∧ s j
  | .ac => s i ∧ s k
  | .bc => s j ∧ s k
  | .abc => s i ∧ s j ∧ s k

theorem all_mono {s t : State} (h : ∀ r, s r → t r) (m : Mask) :
    allIn s m → allIn t m := by
  cases m <;> simp only [allIn] <;> grind

inductive Edge where
  | fx (r : Bit) | fy (r : Bit) | gx (r : Bit) | gy (r : Bit) | d (m : Mask)
open Edge
abbrev Menu := Edge → Prop
def firm (A : Menu) : Edge → Prop
  | fx _ => True
  | fy r => ¬ A (fx r)
  | gx r => ¬ A (gy r)
  | gy _ => True
  | d m => allIn (fun r => ¬ A (fx r)) m
def worker (A : Menu) : Edge → Prop
  | fx r => ¬ A (gx r)
  | fy _ => True
  | gx _ => True
  | gy r => ¬ A (fy r)
  | d _ => True
def pick (c : Menu → Menu) (A : Menu) (e : Edge) := A e ∧ c A e

def Subs (c : Menu → Menu) := ∀ U V : Menu, (∀ e, U e → V e) →
  ∀ e, U e → pick c V e → pick c U e

theorem substitutes : Subs firm ∧ Subs worker := by
  constructor
  · intro U V h e he hp
    refine ⟨he, ?_⟩
    have t := hp.2
    cases e with
    | d m => exact all_mono (s := fun r => ¬ V (fx r)) (t := fun r => ¬ U (fx r)) (fun r hn hu => hn (h _ hu)) m t
    | fx _ | gy _ => trivial
    | fy r => exact fun hv => t (h _ hv)
    | gx r => exact fun hv => t (h _ hv)
  · intro U V h e he hp
    refine ⟨he, ?_⟩
    have t := hp.2
    cases e <;> simp only [worker] at t ⊢ <;> grind

def offer (A : Menu) (e z : Edge) := z = e ∨ A z
def Stable (A : Menu) :=
  (∀ e, A e → pick firm A e ∧ pick worker A e) ∧
  ∀ e, ¬ A e → ¬ (pick firm (offer A e) e ∧ pick worker (offer A e) e)

lemma equations (A : Menu) : Stable A ↔ ∀ e, A e ↔ firm A e ∧ worker A e := by
  have eq (e : Edge) :
      (pick firm (offer A e) e ∧ pick worker (offer A e) e) ↔ firm A e ∧ worker A e := by
    cases e <;> simp [pick, firm, worker, offer]
  constructor
  · intro h e
    refine ⟨fun he => ⟨(h.1 e he).1.2,(h.1 e he).2.2⟩, fun he => ?_⟩
    by_contra hn
    exact h.2 e hn ((eq e).mpr he)
  · intro h
    exact ⟨fun e he => ⟨⟨he,((h e).mp he).1⟩,⟨he,((h e).mp he).2⟩⟩,
      fun e hn hp => hn ((h e).mpr ((eq e).mp hp))⟩

def outcome (s : State) : Menu
  | fx r => ¬ s r
  | fy r => s r
  | gx r => s r
  | gy r => ¬ s r
  | d m => allIn s m

theorem cube (A : Menu) : Stable A ↔ ∃ s : State, A = outcome s := by
  rw [equations]
  constructor
  · intro h
    refine ⟨fun r => ¬ A (fx r), ?_⟩
    have y (r : Bit) : A (fy r) ↔ ¬ A (fx r) := by simpa [firm,worker] using h (fy r)
    have g (r : Bit) : A (gy r) ↔ A (fx r) := by simpa [firm,worker,y] using h (gy r)
    have x (r : Bit) : A (gx r) ↔ ¬ A (fx r) := by simpa [firm,worker,g] using h (gx r)
    funext e
    apply propext
    cases e with
    | d m => simpa [firm, worker, outcome] using h (d m)
    | _ => simp [outcome,y,g,x]
  · rintro ⟨s,rfl⟩ e
    cases e <;> simp [outcome,firm,worker]

/-- All workers compare their rosters by choice on the union. -/
def Better (s t : State) := ∀ e,
  pick worker (fun z => outcome s z ∨ outcome t z) e ↔ outcome t e

theorem order (s t : State) : Better s t ↔ ∀ r, s r → t r := by
  constructor
  · intro h r hr
    exact (h (gx r)).mp ⟨Or.inl hr, trivial⟩
  · intro h e
    cases e with
    | d m =>
      have hm := all_mono h m
      simp [pick,worker,outcome,or_iff_right_of_imp hm]
    | _ => simp [pick,worker,outcome] ; grind

def state (x y z : Prop) : State
  | i => x
  | j => y
  | k => z

theorem exhaust (s : State) : s = state (s i) (s j) (s k) := by
  funext r; cases r <;> rfl

structure Law where
  o : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  ab : ℝ
  ac : ℝ
  bc : ℝ
  abc : ℝ
  pos : 0 ≤ o ∧ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ ab ∧ 0 ≤ ac ∧ 0 ≤ bc ∧ 0 ≤ abc
  total : o + a + b + c + ab + ac + bc + abc = 1

abbrev Table := Edge → ℝ
open scoped Classical in
def matrix (p : Law) (e : Edge) : ℝ :=
  (if outcome (state False False False) e then p.o else 0) +
  (if outcome (state True False False) e then p.a else 0) +
  (if outcome (state False True False) e then p.b else 0) +
  (if outcome (state False False True) e then p.c else 0) +
  (if outcome (state True True False) e then p.ab else 0) +
  (if outcome (state True False True) e then p.ac else 0) +
  (if outcome (state False True True) e then p.bc else 0) +
  (if outcome (state True True True) e then p.abc else 0)

def RandomStable (x : Table) := ∃ p : Law, x = matrix p

/-- Cumulative probabilities at the two acceptable ranks of x,y,
    and at the unique acceptable rank of each d. -/
def Below (x y : Table) :=
  (∀ r, x (gx r) ≤ y (gx r) ∧ x (gx r) + x (fx r) ≤ y (gx r) + y (fx r) ∧
        x (fy r) ≤ y (fy r) ∧ x (fy r) + x (gy r) ≤ y (fy r) + y (gy r)) ∧
  ∀ m, x (d m) ≤ y (d m)

lemma ranks (p : Law) (r : Bit) :
    matrix p (gx r) = matrix p (d (match r with | i => .a | j => .b | k => .c)) ∧
    matrix p (fy r) = matrix p (gx r) ∧
    matrix p (gx r) + matrix p (fx r) = 1 ∧
    matrix p (fy r) + matrix p (gy r) = 1 := by
  cases r <;> simp [matrix,outcome,state,allIn] <;> linarith [p.total]

theorem tails (p q : Law) :
    Below (matrix p) (matrix q) ↔ ∀ m, matrix p (d m) ≤ matrix q (d m) := by
  refine ⟨fun h => h.2, fun h => ⟨?_,h⟩⟩
  intro r
  obtain ⟨a,b,c,e⟩ := ranks p r
  obtain ⟨f,g,l,n⟩ := ranks q r
  rw [c,e,l,n,b,g,a,f]
  exact ⟨h _,le_rfl,h _,le_rfl⟩

theorem identify {p q : Law} (h : ∀ m, matrix p (d m) = matrix q (d m)) : p = q := by
  have ha := h .a
  have hb := h .b
  have hc := h .c
  have hd := h .ab
  have he := h .ac
  have hf := h .bc
  have hg := h .abc
  simp [matrix,outcome,state,allIn] at ha hb hc hd he hf hg
  have ht := p.total
  have hu := q.total
  cases p; cases q
  simp only [Law.mk.injEq]
  repeat' apply And.intro
  all_goals simp only at *; linarith

def P : Law := ⟨0,0,0,1/2,1/2,0,0,0,by norm_num,by norm_num⟩
def Q : Law := ⟨0,0,1/2,0,0,1/2,0,0,by norm_num,by norm_num⟩
def R : Law := ⟨1/2,0,0,0,0,0,0,1/2,by norm_num,by norm_num⟩
def S : Law := ⟨0,0,0,0,1/2,1/2,0,0,by norm_num,by norm_num⟩

def Bound (x : Table) :=
  RandomStable x ∧ Below (matrix P) x ∧ Below (matrix Q) x

theorem two_bounds : Bound (matrix R) ∧ Bound (matrix S) := by
  refine ⟨⟨⟨R,rfl⟩,?_,?_⟩,⟨⟨S,rfl⟩,?_,?_⟩⟩
  all_goals
    apply (tails _ _).mpr
    intro m
    cases m <;> norm_num [matrix,outcome,state,allIn,P,Q,R,S]

theorem capacity {x : Table} (h : RandomStable x) :
    x (d .ab) + x (d .ac) ≤ x (d .a) + x (d .abc) := by
  obtain ⟨p,rfl⟩ := h
  simp [matrix,outcome,state,allIn]
  linarith [p.pos.2.1]

theorem no_interpolation (x : Table) (h : Bound x)
    (u : Below x (matrix R)) (v : Below x (matrix S)) : False := by
  have a := h.2.1.2 .ab
  have b := h.2.2.2 .ac
  have c := u.2 .a
  have e := v.2 .abc
  norm_num [matrix,outcome,state,allIn,P,Q,R,S] at a b c e
  linarith [capacity h.1]

theorem no_join :
    ¬ ∃ x, Bound x ∧ ∀ y, Bound y → Below x y := by
  rintro ⟨x,h,least⟩
  exact no_interpolation x h (least _ two_bounds.1) (least _ two_bounds.2)

open scoped Classical in
def mass (p : Law) (s : State) : ℝ :=
  if s i then
    if s j then (if s k then p.abc else p.ab) else (if s k then p.ac else p.a)
  else
    if s j then (if s k then p.bc else p.b) else (if s k then p.c else p.o)

def Chain (p : Law) :=
  ∀ s t : State, 0 < mass p s → 0 < mass p t → Better s t ∨ Better t s

/-- Even the necessary comparability test for these two atoms fails. -/
theorem midpoint_obstruction :
    ¬ ∃ p : Law, matrix p = matrix P ∧ Chain p := by
  rintro ⟨p,h,hc⟩
  have eq : p = P := identify (fun m => congrFun h (d m))
  subst p
  have hh := hc (state True True False) (state False False True)
    (by norm_num [mass,state,P]) (by norm_num [mass,state,P])
  rcases hh with a | b
  · exact (order _ _ |>.mp a) i trivial
  · exact (order _ _ |>.mp b) k trivial

#print axioms substitutes
#print axioms cube
#print axioms order
#print axioms exhaust
#print axioms tails
#print axioms identify
#print axioms two_bounds
#print axioms capacity
#print axioms no_interpolation
#print axioms no_join
#print axioms midpoint_obstruction
end
end StableCube
