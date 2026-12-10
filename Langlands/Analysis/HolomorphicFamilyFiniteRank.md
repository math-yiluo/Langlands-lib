# Finite rank of holomorphic families of functions

This module proves that finite-dimensionality of the span of a family of
functions propagates through a holomorphic parameter: if `g s` is a family of
complex functions on a set `X`, depending holomorphically on `s` in a connected
open subset `B` of `ℂⁿ`, and the span of `g s` is finite-dimensional for all
`s` in a nonempty open part of `B`, then it is finite-dimensional for every
`s ∈ B`. The finite rank is detected by determinants of matrices of values,
which are holomorphic in `s`; the Baire category theorem bounds the rank on a
nonempty open set, and the identity theorem carries the vanishing of the
determinants to all of `B`.

The result is elementary. The module
`Langlands.Covering.CentralCoverTorusCenterFinite` applies it to the span of the
values of central elements of the enveloping algebra on continued Eisenstein
series.

## Linear algebra

Here `X` is an arbitrary type and functions are complex valued.

- `exists_det_ne_zero_of_linearIndependent`: linearly independent functions
  `v₀, …, v_{m-1}` on `X` admit points `x₀, …, x_{m-1}` with
  `det (vᵢ(xⱼ)) ≠ 0`. Induction on `m`: choose points `x'` for the first `m`
  functions. If every choice of a last point `y` made the determinant vanish,
  expansion along the last column (`Matrix.det_succ_column`) would give a
  linear relation `∑ Cᵢ vᵢ(y) = 0` for all `y`, whose coefficients `Cᵢ` are
  signed minors independent of `y`; the coefficient of `v_m` is, up to sign,
  the determinant for `x'`, which is nonzero, contradicting independence.
- `det_eq_zero_of_finrank_span_le`: if the span of a family `g : ι → X → ℂ` has
  dimension at most `k`, every matrix `(g (zᵢ) (xⱼ))` of size `k + 1` has
  determinant zero. The `k + 1` vectors `g (zᵢ)` of the span are linearly
  dependent; a dependence relation is a nonzero vector `c` with `c ⬝ A = 0` for
  the matrix `A`, so `det A = 0` (`Matrix.exists_vecMul_eq_zero_iff`).
- `finrank_span_le_of_forall_det_eq_zero`: conversely, if all these
  determinants of size `k + 1` vanish, the span is finite-dimensional of
  dimension at most `k`. Take a linearly independent subset `b` of the range of
  `g` spanning the same space (`exists_linearIndependent`). Any injective map
  `Fin (k + 1) → b` would give `k + 1` independent members of the family and,
  by the first result, points with nonzero determinant. Hence `b` is finite with
  at most `k` elements, and the span has dimension at most `k`.

## Holomorphic families

- `finiteDimensional_span_of_holomorphic_family`: let
  `g : ℂⁿ → ι → X → ℂ` be such that `s ↦ g s i x` is holomorphic on an open
  preconnected set `B` for every `i` and `x`, let `O` be open with `B ∩ O`
  nonempty, and suppose the span of `g s` is finite-dimensional for every
  `s ∈ B ∩ O`. Then the span of `g s₀` is finite-dimensional for every
  `s₀ ∈ B`.

  Proof. For each size `k + 1`, indices `z` and points `x`, the determinant
  `det_{k,z,x}(s) = det (g s (zᵢ) (xⱼ))` is a polynomial in values of `g s`,
  hence holomorphic on `B`. On the open set `U = B ∩ O`, a locally compact
  Hausdorff space, the closed sets `A_k = {t | all determinants of size k + 1
  vanish at t}` cover `U` by `det_eq_zero_of_finrank_span_le`. The Baire
  category theorem (`nonempty_interior_of_iUnion_of_closed`) gives `k` and a
  point `t₁` in the interior of `A_k`. Each `det_{k,z,x}` vanishes near `t₁`,
  hence on all of the preconnected set `B` by the identity theorem
  `Meromorphic.eqOn_zero_of_isPreconnected_of_eventuallyEq_zero` of
  `Langlands.Analysis.Meromorphic.IdentityTheorem`. At `s₀` all determinants of
  size `k + 1` vanish, and `finrank_span_le_of_forall_det_eq_zero` concludes.
