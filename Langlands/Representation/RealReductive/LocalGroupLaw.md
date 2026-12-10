# The local group law for the exponentials of a skew series on `𝔤`

Module: `Langlands.Representation.RealReductive.LocalGroupLaw`
(namespace `Langlands.RealReductive.LocalGroupLaw`).

Let `R : RealReductiveGroup 𝔸 G` be a linear real reductive group with Lie algebra
`𝔤 = R.lieAlgebra ⊆ 𝔸`; `𝔸` carries the normed algebra structure `moduleNormedRing`. Let
`S : SkewSeries 𝔤 V H` be a skew series (`Langlands.Analysis.SkewExponential`) whose bracket
is the commutator of `𝔸`: `S.br X Y = X Y - Y X`. Its isometries `S.U Z` are defined for
`S.R ‖Z‖ < 1`. The module shows that they satisfy the group law of the exponential near `0`.
This is the step in the construction of a unitary globalization where the operators assigned
to `exp Z` are shown to multiply correctly for small `Z`. In Wallach, *Real Reductive Groups I*,
proof of Theorem 6.A.4.2 (printed pp. 221–224), the module is first reduced to an irreducible
one and realized as the `K`-finite vectors of a Hilbert representation `π₁` (his 4.2.5). The
products of the operators `A(log g)`, for `g` near `1`, and of elements of `K` are compared
with the corresponding products of `π₁` through the orthogonal projections onto finite sets
of `K`-types (steps (1) and (5), pp. 222–223). The group law is then inherited from `π₁`. The
proof here uses no Hilbert realization. Along the curve `μ(s) = log (exp X exp (s Y))` it
differentiates both sides with the `dexp` formula. The difference then satisfies a linear
differential equation with zero initial value, and uniqueness gives the law.

## Main results

- `exists_delta_log`: for `ε > 0` there is `δ > 0` such that for `‖X‖, ‖Y‖ < δ` in `𝔸` the
  product `exp X exp Y` lies in the target of the local homeomorphism `exp` near `0`
  (`Langlands.LinearLieGroup.expPartialHomeomorph`), and its logarithm has norm `< ε`.
- `exists_delta_log_mem`: the same for `X, Y ∈ 𝔤`, with the logarithm of `exp X exp Y` in
  `𝔤`, and with the ball of radius `ε'` inside the source of the local homeomorphism.
- `exists_localLaw` (the local group law): there is `δ > 0` such that
  `S.U X (S.U Y x) = S.U Z x` for all `x ∈ H` whenever `X, Y, Z ∈ 𝔤`,
  `‖X‖, ‖Y‖, ‖Z‖ < δ` and `exp Z = exp X exp Y` in `𝔸`.

## Proofs

- `exists_delta_log`: continuity of `(X, Y) ↦ exp X exp Y` at `(0, 0)`, the openness of the
  target, and continuity of the local logarithm at `1`.
- `exists_delta_log_mem`: in addition, `log (exp X exp Y)` lies in `𝔤` because
  `exp X exp Y` lies in `G` and `𝔤` is the Lie algebra of the closed subgroup `G`
  (`RealReductiveGroup.isExpLieAlgebra`: near `0`, the elements of `𝔸` whose exponential lies
  in `G` are exactly the elements of `𝔤`).
- `exists_localLaw`. Take `δ ≤ min(δ₀, 1/(2 S.R))`, with `δ₀` from `exists_delta_log_mem` for
  `ε = 1/(2 S.R)`. For `s ∈ [0, 1]` let `μ(s) = log (exp X exp (s Y)) ∈ 𝔤`. It is
  differentiable (the local logarithm is smooth, since `exp` has invertible derivative near
  `0`), `μ(0) = X`, and `S.R ‖μ(s)‖ < 1`. Since `exp (μ s') = exp X exp (s' Y)` for `s'` near
  `s`, `OperatorExp.psi_eq_of_exp_eq` gives `psi (br(·, μ s)) (μ' s) = Y`. Then
  `SkewSeries.U_comp_of_curve` (from `Langlands.Analysis.SkewExponential`) yields
  `S.U X (S.U Y x) = S.U (μ 1) x`. Finally `exp Z = exp X exp Y = exp (μ 1)` with `Z` and `μ 1`
  in the source of the local homeomorphism, so `Z = μ 1`.
