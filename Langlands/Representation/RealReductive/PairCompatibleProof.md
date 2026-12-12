# The Harish-Chandra pair of a linear real reductive group is compatible

`Langlands.RealReductive.RealReductiveGroup.harishChandraPair_isCompatible` proves
`R.harishChandraPair.IsCompatible` for each linear real reductive group `R`.
`Langlands.RealReductive.harishChandraPairCompatible` assembles these proofs into
`Langlands.RealReductive.HarishChandraPairCompatibleStatement`.

## Real form and tangent vectors

Write `𝔤₀ = R.lieAlgebra`, `𝔤 = ℂ ⊗[ℝ] 𝔤₀`, and `K = R.maximalCompact`. The real
form is the range of `X ↦ 1 ⊗ X`. The tensor identities for sums, real scalar
multiplication and brackets establish closure. Each pure tensor `z ⊗ X` is
`z • (1 ⊗ X)`, so tensor induction gives the spanning property. The composite of
`TensorProduct.map Complex.imLm LinearMap.id` with `TensorProduct.lid` sends
`z ⊗ X` to `Im(z) • X`. It vanishes on the real form and sends `i • (1 ⊗ X)` to
`X`. This gives the intersection condition. The formula `pairAdjoint_tmul`
shows that the adjoint action of `K` preserves the range.

A tangent curve `γ` passes through `1` and has tangent vector `1 ⊗ Y`, where `Y`
is the derivative of the ambient curve `g(t) = R.toUnits (γ t)` at `0`.
The proof uses `moduleNormedRing` and `moduleNormedAlgebra` on the ambient
finite-dimensional algebra with its given module topology. Since `γ t` is in
`K`, the Cartan fixed-point equation gives `g(t)† = g(t)⁻¹`. The involution is a
continuous real-linear map, so the inverse curve has derivative `Y†`.
Differentiating `g(t)⁻¹ g(t) = 1` at `0` gives `Y† + Y = 0`.
This shows `Y ∈ R.realKAlgebra`, and `1 ⊗ Y ∈ R.kAlgebra` by base change.
It also gives `isPairTangent_inv`, which identifies the tangent of the inverse
curve with `-(1 ⊗ Y)`. Conversely, for
each `Y ∈ R.realKAlgebra`, `isPairTangent_maximalCompactOneParameter` realizes
`1 ⊗ Y` as the derivative vector of `t ↦ exp (t • Y)` in `K`. These vectors
span `R.kAlgebra` by `kAlgebra_toSubmodule_eq_span`.

## Adjoint action

For `k ∈ K` with `u = R.toUnits k`, the conjugated curve passes through `1`
and has ambient derivative `u Y u⁻¹` by the derivative rules for multiplying
by constants. The formulas `coe_maximalCompactAdjoint` and `pairAdjoint_tmul`
identify this tangent vector in `𝔤` with `Ad(k) (1 ⊗ Y)`.

To differentiate `Ad(γ t)`, first take `Z ∈ 𝔤₀`. The derivative of the inverse
curve is `-Y`, so the product rule gives `Y Z - Z Y` for the derivative of
`g(t) Z g(t)⁻¹`. For a pure tensor `z ⊗ Z` and a complex-linear functional
`ℓ`, the test `T ↦ ℓ (z ⊗ T)` is real-linear on `𝔤₀`. The proof extends it to
the ambient algebra using `LinearMap.exists_extend` and composes its
continuous linear extension with the ambient derivative. By `bracket_tmul`
the resulting derivative is `ℓ ⁅1 ⊗ Y, z ⊗ Z⁆`. Tensor induction gives the
formula for arbitrary `y ∈ 𝔤`, using addition of derivatives in the sum case.

## Sources

- A. W. Knapp and D. A. Vogan, *Cohomological Induction and Unitary
  Representations*, Princeton University Press, 1995, (1.64)–(1.65), printed
  p. 67 (PDF p. 89). `knapp-vogan-1995-cohomological-induction`, SHA-256
  `c41bc01a21f09a611f033a502dcdc3eceb34f4c854c274dbf3bfc7a8bc84d824`.
- N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988, §§2.1.1,
  2.1.4–2.1.5, printed pp. 42–44 (PDF pp. 62–64).
  `wallach-1988-real-reductive-groups-i`, SHA-256
  `c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`.

[The statement page](PairCompatible.md) relates the compatibility fields to
(1.64)–(1.65) and the Cartan fixed subgroup to Wallach's description of `K`.
