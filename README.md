# A midpoint test for random stable lattices without aggregate demand

[Zenodo DOI](https://doi.org/10.5281/zenodo.25749338)

**Independent preprint · 2026-12-29** · [Yuanhongde Wang](https://orcid.org/0009-0002-0915-1481) · [Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex)

Negative answer to the substitutes-only extension in [Juárez, Neme and Oviedo, GEB 132 (2022), author version §6, p. 18](https://arxiv.org/pdf/2002.08156#page=18). With four firms and unit-demand workers, stochastic dominance on ex post stable matrices need not have joins, even for a Boolean deterministic lattice. For finite strict subset preferences with substitutes, the ordered-representation construction works exactly when every stable pair conserves edge counts under join and meet. Not a characterization of arbitrary orders or a priority claim.

否定回答 [Juárez、Neme、Oviedo，GEB 132 (2022)，作者版 §6 第18页](https://arxiv.org/pdf/2002.08156#page=18) 中只保留可替代性的推广问题。四家企业、单位需求工人且确定性稳定格为布尔格时，事后稳定边际矩阵按工人一阶随机占优仍可缺上确界。有限市场、严格子集偏好及双侧可替代性下，原文有序表示构造成立当且仅当每对稳定匹配替换为上下确界时各边出现次数守恒。不刻画任意另定偏序，不主张首解。

## Verification

Lean 4.36.0, pinned Mathlib, 11 standard-axiom checks. Acceptable-edge rules, substitutes, stable cube, worker comparisons, law identification, no join over all real laws and midpoint obstruction. Strict preference implementation, translation to the economic model and the general midpoint characterization are proved on paper.

[Lean source](Key.lean) · [Reproduction log](VERIFICATION.txt). The manuscript is not an end-to-end Lean proof. This AI-assisted preprint has not been peer reviewed. The venues cited below are sources of the questions, not publication venues for this work. No priority claim is made.

## Problem sources and related work

- [Juárez, Neme and Oviedo · Games and Economic Behavior 132 (2022), 255–273](https://doi.org/10.1016/j.geb.2021.12.005)
- [Author version §6, p. 18 · extension beyond LAD](https://arxiv.org/pdf/2002.08156#page=18)
- [Definition 2, p. 11 · side comparisons](https://arxiv.org/pdf/2002.08156#page=11)
- [Faenza and Zhang · Mathematical Programming 197 (2023), 721–760](https://doi.org/10.1007/s10107-022-01838-z)
- [En and Faenza · deterministic lattice realization](https://arxiv.org/pdf/2504.17916)
- [Karzanov · cardinal monotonicity and rotations](https://arxiv.org/pdf/2408.17067)

## Reproduce

Use the pinned Lean toolchain via elan, Python 3.10+ for any finite tests, and Tectonic for the PDF.

```sh
lake update
lake exe cache get
sh verify.sh
tectonic --untrusted paper/main.tex
```

## Citation and rights

See [citation metadata](CITATION.cff) and the [license](LICENSE). Copyright © 2026 Yuanhongde Wang. All rights reserved.
