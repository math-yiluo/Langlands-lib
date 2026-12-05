# A residual trace test function on `GL_n`

The module `Langlands.BaseChange.ResidualTraceTest` (namespace
`Langlands.BaseChange.ResidualTrace`) defines an explicit function on `GL_n(F)`, built from a
matrix `γ₀`, an element `ϖ` and an additive character `χ` of the residue field. Over a
nonarchimedean local field the function is locally constant. It has compact support when
`n` is positive and `γ₀` is an integral matrix with invertible reduction
(`hasCompactSupport_testFunction`). Without the invertibility hypothesis the support can fail
to be compact; for example, in rank one with `γ₀ = 0` the support is `𝔭 ∖ {0}`.

Two further modules use the function. `Langlands.BaseChange.ResidualTraceCuspidal` proves
vanishing constant terms under additional hypotheses: `ϖ` is a uniformizer, the reduction of
`γ₀` has an irreducible characteristic polynomial, and `χ` is nontrivial. Without them the
constant terms need not vanish; for example, for `γ₀ = 1` in rank two the constant term along
the upper unipotent radical at `x = y = 1` is a positive Haar mass.
`Langlands.BaseChange.ResidualTraceOrbital` proves nonvanishing of the `κ`-orbital integrals,
assuming in addition that `F` has characteristic zero and that `κ` is unramified with
`κ ^ n = 1`.

The construction is internal to the Library and is not taken from a source. It replaces the
character of a cuspidal representation of `GL_n(F_q)`, as in Henniart (Ann. of Math. 123, 1986,
5.20), with an additive character of the trace at the next congruence level.

Notation follows `Langlands.LocalField.IntegralMatrixReduction`: `IsIntegralMatrix`,
`IsSmallMatrix`, `reduce`, and the residue map `AffineGeneric.resOf`.

## Definitions

- `residualNbhd γ₀`: the elements `x` of `GL_n(F)` with `x - γ₀` small, that is,
  `x ∈ γ₀ + 𝔭 M_n(𝒪)`.
- `tracePhase γ₀ ϖ x := resOf (ϖ⁻¹ (tr x - tr γ₀))`, an element of the residue field.
- `testFunction γ₀ ϖ χ`: the function equal to `χ (tracePhase γ₀ ϖ x)` on `residualNbhd γ₀`
  and to `0` elsewhere.

## Results

- `testFunction_of_mem`, `testFunction_of_not_mem`: the two cases of the definition.
  `addChar_ne_zero` and `testFunction_ne_zero`: character values are nonzero, so the function
  is nonzero on the neighbourhood. `testFunction_eq_of_trace_eq`: on the neighbourhood, the
  function depends only on the trace.
- For integral `γ₀`: elements of the neighbourhood are integral with reduction `reduce γ₀`
  (`isIntegralMatrix_of_mem`, `reduce_of_mem`). If moreover `(reduce γ₀).det ≠ 0`, their
  inverses are integral (`isIntegralMatrix_inv_of_mem`).
- `mul_mem_residualNbhd` (for integral `γ₀`): if `a - 1` is small and `z` lies in the
  neighbourhood, then so does `a z`. `isSmallMatrix_inv_sub_one` (no hypothesis on `γ₀`): if
  `a - 1` is small and `a⁻¹` is integral, then `a⁻¹ - 1` is small.
- `tracePhase_mul`: let `γ₀` be integral and `ϖ` a uniformizer
  (`GeneralLinear.Iwasawa.IsUniformizingElement`). If the matrices `a - 1` and `z - γ₀` are
  small, then `tracePhase γ₀ ϖ (a z) = resOf (ϖ⁻¹ tr((a - 1) γ₀)) + tracePhase γ₀ ϖ z`. Write
  `a z - γ₀ = (a - 1) γ₀ + (a - 1)(z - γ₀) + (z - γ₀)`. The middle term lies in `𝔭²`, so its
  trace divided by `ϖ` is small and does not change the residue. The other two terms divided
  by `ϖ` are integral because `γ₀` is integral, and the residue map is additive on integral
  elements.
- `testFunction_mul_left`: let `γ₀` be integral, `ϖ` a uniformizer, and `a ∈ GL_n(F)` with
  `a - 1` small and `a⁻¹` integral. Then for every `z ∈ GL_n(F)`,
  `testFunction γ₀ ϖ χ (a z) = χ (resOf (ϖ⁻¹ tr((a - 1) γ₀))) · testFunction γ₀ ϖ χ z`. Both
  sides vanish off the neighbourhood, because `a` and `a⁻¹` preserve it.
- Without integrality of `γ₀` these three results fail. For example, over `ℚ₂` in rank one
  take `γ₀ = 1/2`, `a = 3` and `z = 5/2`. Then `a - 1` and `z - γ₀` are small, but
  `a z - γ₀ = 7` is not.
- Topology (for `F` a nonarchimedean local field): `isOpen_residualNbhd` and
  `isLocallyConstant_testFunction`. Entries of nearby elements differ by small elements, and
  the residue map is locally constant (`resOf_eventuallyEq`).
- `hasCompactSupport_testFunction` (for `n = m + 1`, `γ₀` integral with
  `(reduce γ₀).det ≠ 0`): the neighbourhood lies in `GL_n(𝒪)`, which is the subgroup
  `Conductor.levelOpenSubgroup F m 0` of the module `Langlands.Representation.Conductor.Congruence`
  (`residualNbhd_subset_integralSubgroup`). That subgroup is compact and closed.
