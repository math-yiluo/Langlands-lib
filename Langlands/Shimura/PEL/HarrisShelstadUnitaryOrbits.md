# Orbits of the Harris group and of the product of unitary groups

Let `G₁ = normOne σ` be the norm-one slice of the real Harris similitude group, `U = normOneUnitary σ ⊆ G₁` its multiplier-one subgroup, and `D.harrisNormOneGroupChart C : U ≃ₜ* ∏_τ U(p_τ, n - p_τ)` the chart used in `HarrisShelstadUnitaryChart`. The subgroup `U` is open and normal of index at most two in `G₁`. This module compares orbital integrals at a point `u ∈ U` over three groups: over `G₁`, with the Harris orbit measures, over `U`, and over the product of unitary groups, with the orbit measures `OrbitMeasures` of the module `Langlands.Representation.RealReductive.UnitaryCartan`. All centralizer measures are normalized by a trace density (`HasTraceDensity`) with respect to the skew-adjoint part of the commutant of the point's matrices.

## Main results

- `exists_unitaryOrbitMeasures`: let `μ` be a Haar measure on `G₁` and `μH` a two-sided Haar measure of trace density `c` on the centralizer of `δ ∈ U` in `G₁`. Then there is a measure `νU` on `U_δ \ U` compatible with the restriction of `μ` to `U` (`unitaryRestriction`) and with the restriction of `μH` to `U_δ` (`unitaryCentralizerRestriction`). Transported by the chart, these give orbit measures of density `c` at the image of `δ`.
- `orbitalIntegral_unitaryOrbitQuotientEquiv`: orbital integrals at the image of `δ`, for transported measures, are orbital integrals on `U` of the pulled-back function.
- `unitaryOrbitMeasures_unique`: at a semisimple point of `U`, two-sided centralizer Haar measures of the same positive trace density `c` coincide. Their quotient measures coincide if both are compatible with the same restricted ambient Haar measure.
- `unitaryOrbitalValues_conj`, `orbitalIntegral_eq_of_unitaryConj_eq`: let `g ∈ G₁` and let `u ∈ U` be semisimple. Take two-sided centralizer Haar measures of the same positive trace density `c` at `u` and `w = g⁻¹ u g`, with quotient measures compatible with the same restricted ambient Haar measure. The orbital integral of `F` at `w` equals the orbital integral at `u` of `v ↦ F(g⁻¹ v g)`. The first theorem also gives equivalence of integrability of the two orbit functions.
- `orbitalValues_comp_unitaryConj_of_mem`: for `x ∈ U` and a quotient measure compatible with a right-invariant centralizer measure, composing with conjugation by `x` preserves integrability and the orbital integral on `U`.
- `sum_orbitalIntegral_unitary_eq` gives the class sum at a semisimple `u ∈ U`. Use a two-sided centralizer Haar measure of trace density `c > 0` and a quotient measure `ν` compatible with the ambient Haar measure `μ` on `G₁`. For the representatives `w b`, `b ∈ B`, of the `U`-conjugacy classes in the `G₁`-conjugacy class of `u`, use two-sided centralizer Haar measures of trace density `c` with quotient measures compatible with the restriction of `μ`. If the orbit function of `F` at `u` is `ν`-integrable, the orbital integrals over `U` of `F|_U` at the points `w b` sum to the orbital integral of `F` over `G₁` at `u`.

## Supporting results

- `hasTraceDensity_iff_unitary`: the Harris trace density and the one of `UnitaryCartan` are the same condition (`Iff.rfl`).
- `HasTraceDensity.comap_of_forall_mem_range`, `HasTraceDensity.map_measurableEquiv`: a trace density passes to the restriction of a measure along a measurable embedding whose range contains every point whose matrices are the exponential of an element of `V`, and to the image of a measure under a measurable equivalence that preserves the matrices.
- `exp_mul_harrisArchimedeanInvolution_exp`, `multiplier_eq_one_of_pointMatrices_eq_exp`: the exponential of a skew-adjoint matrix family is unitary, so a point whose matrices are such an exponential has multiplier one and lies in `U`.
- `unitaryConj D g : U ≃ₜ* U`, `v ↦ g⁻¹ v g` for `g ∈ G₁`, with `conj_mem_normOneUnitary` and `conj_inv_mem_normOneUnitary` (normality of `U`). `map_unitaryConj_unitaryRestriction`: the restriction of a Haar measure of `G₁` to `U` is invariant under `unitaryConj`, because `G₁` is unimodular.
- `mem_normOneUnitary_iff`, `mul_mem_normOneUnitary_of_not_mem`, `mul_inv_mem_normOneUnitary_of_not_mem`, `inv_mul_mem_normOneUnitary_of_not_mem`: `U` is the kernel of the sign of the multiplier, so it has index at most two.
- `unitaryAmbientMeasure`, `unitaryCentralizerEquiv`, `unitaryOrbitQuotientEquiv`, `unitaryCentralizerMeasure`: the chart's images of the restricted ambient measure, of the centralizer of `δ` in `U`, and of the orbit `U_δ \ U`. `eq_centralizerLie`: the skew-adjoint commutant of the matrices of `δ` is the centralizer Lie algebra of its image. `hasTraceDensity_unitaryCentralizerRestriction`, `hasTraceDensity_unitaryCentralizerMeasure`: restriction and transport keep the trace density.

## Proofs

A two-sided centralizer Haar measure restricted to the open subgroup `U_δ = G_{1,δ} ∩ U` keeps its invariance on both sides. It keeps its trace density because a point of `G₁` whose matrices are the exponential of a skew-adjoint element of the commutant has multiplier one and lies in `U`. A compatible quotient measure on `U_δ \ U` exists by `compatibleMeasureExists`. The chart transports measures and orbital integrals through the Library's `twistedOrbitalEquiv` construction with the identity automorphism.

At a semisimple point, the trace form on the skew-adjoint commutant is nondegenerate by `productMatrixTraceForm_nondegenerate_skewCommutant`. The common positive trace density determines the centralizer Haar measure by `eq_of_hasTraceDensity`, and `IsCompatible.unique` determines the quotient measure for the fixed ambient measure. The conjugation formula transports the orbit measures at a semisimple `u` along `unitaryConj D g`. The automorphism preserves the restricted ambient Haar measure and the positive trace density, so uniqueness identifies the transported measures with the given measures at `g⁻¹ u g`.

For the class sums, the proof uses the open subgroup comparison of the module `Langlands.TraceFormula.OpenSubgroupOrbitalIntegral`. There are three cases.

- If `U = G₁`, then `orbitalIntegral_eq_of_forall_mem` applies, and `B` has one element.
- If the centralizer of `u` in `G₁` contains a point `h₁ ∉ U`, then `G₁ = U ⊔ h₁ U`. Every `G₁`-conjugate of `u` in `U` is a `U`-conjugate, so `B` again has one element, and `orbitalIntegral_eq_of_centralizer_not_le` applies.
- If the centralizer lies in `U` and some `g ∉ U` exists, then the `G₁`-class of `u` splits into the `U`-classes of `u` and of `g⁻¹ u g`. Then `B` has two elements, and `orbitalIntegral_eq_add_of_centralizer_le` gives the sum.

In each case the representatives `w b` are matched with `u` or `g⁻¹ u g` by a conjugation in `U`, which does not change orbital integrals (`orbitalValues_comp_unitaryConj_of_mem`, `orbitalIntegral_eq_of_unitaryConj_eq`).
