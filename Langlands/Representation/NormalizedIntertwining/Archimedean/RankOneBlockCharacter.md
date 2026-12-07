# Character formulas for archimedean blocks of size one

Let `b` be an irreducible admissible block of size one whose Langlands parameter is a
single character `χ`, real (`realRankOneBlock_eval`) or complex
(`complexRankOneBlock_eval`). Then every `K`-finite function `f` of `b` satisfies
`f(g) = χ(det g) f(1)` for all `g ∈ GL_1(F)`, `F = ℝ` or `ℂ`: it is a scalar multiple of
the character composed with the determinant.

The real formula uses `RealRankOneStandardModule.eval_formula`. The complex
formula follows from principal-series covariance at a diagonal element.

Irreducibility makes the nonzero parameter intertwiner surjective. A nonzero
source vector is nowhere zero. The compact intertwining identity gives the
ratio of its image to the source vector on the compact subgroup. The
infinitesimal intertwining identity gives the same scalar logarithmic
derivatives in the source and image, so their ratio has zero derivative on
each positive radial ray. Every invertible matrix of size one is a positive
real multiple of a compact element, which gives the formula at every
group element.

These formulas identify the function-space realization of the
rank-one discrete parameters in Mœglin–Waldspurger (1989), §I.3,
using the standard-module parameter relations in `NormalizingFactor`.
