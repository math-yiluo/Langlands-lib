# The singular set of a product of unitary groups is Haar-null

Module `Langlands.Representation.RealReductive.UnitaryCartan.SingularNull`.

Let `ι` be a finite index type and `G = productUnitaryGroup ι n p`, the unitary group of the
signature adjoint `σ` on `A = ProductMatrices ι n = ι → M_n(ℂ)` (module
`Langlands.Representation.RealReductive.UnitaryCartan`), with Lie algebra
`𝔤 = unitaryLie ι n p = {Y | σ Y = -Y}` (module `UnitaryCartan.LieStructure`). A point `g` of `G`
is regular (`IsRegularPoint ι n p g`) when the characteristic polynomial of each factor `g_i` has
`n` distinct roots.

The module proves that the non-regular points of `G` form a null set for every Haar measure. This
is the standard fact that the singular set of a real reductive group has Haar measure zero, which
the Weyl integration formula uses to integrate over the regular set only.

## Main results

- `measure_setOf_not_isRegularPoint`: for every Haar measure `μG` on `G`,
  `μG {g | ¬ IsRegularPoint ι n p g} = 0`.
- `roots_nodup_iff_matrixSingularResultant_ne_zero`: a complex `n × n` matrix has `n` distinct
  eigenvalues exactly when `matrixSingularResultant A ≠ 0`, where
  `matrixSingularResultant A` is the resultant of `charpoly A` and its derivative, with the
  Sylvester sizes `n` and `n - 1`. It commutes with ring homomorphisms applied entrywise
  (`matrixSingularResultant_map`).
- `charpoly_smul_eq`, `roots_nodup_smul_iff`: over a field, `charpoly (s • A)` is
  `s ^ n · charpoly A (s⁻¹ X)` for `s ≠ 0`; hence scaling a complex matrix by a nonzero scalar does
  not change whether its eigenvalues are distinct.
- `ae_eval_ofReal_ne_zero`: a complex polynomial `Q` in `d` variables that is nonzero at some
  real point `v₁` is nonzero at almost every real point of `ℝ^d` (Lebesgue measure).
- `unitaryCayleyChart ι n p g₀ v`: the Cayley chart of `G` at `g₀`,
  `v ↦ g₀ (1 + X_v)(1 - X_v)⁻¹`, where `X_v = unitaryLieVector ι n p v` is the element of `𝔤`
  with coordinates `v ∈ ℝ^{dim 𝔤}` in the basis `unitaryLieBasis ι n p` (`Module.finBasis`); the
  value is `g₀` when `1 - X_v` is not invertible. On its domain
  `{v | IsUnit (1 - X_v)}`, which is open (`isOpen_unitaryCayleyDomain`), the chart is `C¹` as a
  map into `A` (`contDiffOn_unitaryCayleyChart`) and injective (`injOn_unitaryCayleyChart`), and
  the image of every neighbourhood of `0` is a neighbourhood of `g₀`
  (`unitaryCayleyChart_image_mem_nhds`).
- `cayleyInverse_mem_unitaryLie`: for `k ∈ G` with `k + 1` invertible, the inverse Cayley
  transform `(k - 1)(k + 1)⁻¹` lies in `𝔤`; `exists_unitaryCayleyChart_eq`: every `h ∈ G` with
  `g₀⁻¹ h + 1` invertible is a value of the chart at `g₀` on its domain.
- `unitaryCayleySingularPoly ι n p g₀`: the complex polynomial in the chart coordinates
  `∏_i matrixSingularResultant (g₀_i (1 + X_i) adj(1 - X_i))`, with `X = unitaryGenericLie` the
  generic element `∑_k x_k X_k` of `𝔤`. Its value at a real point `v` is the same product with
  `X_v` in place of `X` (`eval_unitaryCayleySingularPoly`), and for `v` in the chart domain the
  chart point is regular exactly when this value is nonzero
  (`isRegularPoint_unitaryCayleyChart_iff`).
- `exists_unitaryCayley_regular`: every Cayley chart has a point of its domain mapped to a regular
  point; `volume_unitaryCayleySingularPoly_eq_zero`: the zero set in `ℝ^{dim 𝔤}` of
  `unitaryCayleySingularPoly ι n p g₀` is Lebesgue-null.

## Proof

**Resultant.** Over `ℂ` the characteristic polynomial splits, so its roots are distinct exactly
when it is separable (`nodup_roots_iff_of_splits`), that is, coprime to its derivative; by
`resultant_eq_zero_iff` (with `natDegree charpoly = n` and `natDegree charpoly' = n - 1`) this is
the nonvanishing of the resultant. The scaling formula for `charpoly (s • A)` is proved by
computing `det (C s⁻¹ X · 1 - A)` after scaling the characteristic matrix by `C s`; the roots of
`charpoly (s • A)` are then the images of those of `charpoly A` under `z ↦ s z`
(`roots_comp_C_mul_X_add_C`), which is injective.

**Real points.** Writing `Q = R + i J` with real polynomials `R, J` (the real and imaginary parts
of the coefficients), `Q(v) = R(v) + i J(v)` at real `v`. One of `R, J` is nonzero at `v₁`, hence
a nonzero real polynomial, which vanishes only on a Lebesgue-null set
(`Langlands.Analysis.ae_eval_ne_zero`, module `Langlands.Analysis.Local.PolynomialZeroSet`).

**Charts.** For `X_v ∈ 𝔤` with `1 - X_v` invertible the Cayley transform lies in `G`
(`cayleyTransform_mul_involution`, module `Langlands.Shimura.Unitary.HarrisUnitaryCayleyChart`),
and the inverse Cayley transform inverts it (`cayleyInverse_cayleyTransform`,
`cayleyTransform_cayleyInverse`), which gives injectivity. Smoothness comes from the smoothness of
`Ring.inverse` at units. For the neighbourhood statement, the map
`h ↦ coordinates of proj_𝔤 (cayleyInverse (g₀⁻¹ h))` is continuous at `g₀` with value `0`
(`analyticAt_cayleyInverse`, `cayleyInverse 1 = 0`), and near `g₀`, where `g₀⁻¹ h + 1` is
invertible, it is a right inverse of the chart, since `cayleyInverse (g₀⁻¹ h)` already lies
in `𝔤` (`cayleyInverse_mem_unitaryLie`, from `involution_cayleyInverse`).

**Singular polynomial.** With `R = (1 - X_v)⁻¹`, the adjugate is `adj(1 - X_v) = det(1 - X_v) R`,
so `g₀_i (1 + X_{v,i}) adj(1 - X_{v,i})` is the nonzero scalar `det(1 - X_{v,i})` times the factor
`i` of the chart point; by `roots_nodup_smul_iff` and the resultant criterion the product of the
resultants is nonzero exactly when the chart point is regular. The evaluation formula is
`matrixSingularResultant_map` for `MvPolynomial.eval`, together with `RingHom.map_adjugate`.

**A regular point in each chart.** Take angles `θ₀` with nonzero Vandermonde product
(`dense_unitaryRegularAngles`, module `UnitaryCartan.Vandermonde`) and let `D_i` be the factors of
the torus point `angleMatrices ι n θ₀`, `B_i` those of `g₀`. The polynomial
`P_i(s) = det(s D_i + B_i)` has constant coefficient `det B_i ≠ 0` (`coeff_det_X_add_C_zero`),
so it is nonzero and has finitely many roots. Since `x ↦ e^{ix}` is injective on `[0, 1]`
(through `Complex.arg_exp_mul_I`), the infinite set `e^{i[0,1]}` contains some `e^{iα}` that is a
root of no `P_i`. The torus point `t` with angles `θ₀ + α` has factors `e^{iα} D_i`; it is regular
(`isRegularPoint_torusPoint_iff`, `unitaryVandermonde_ne_zero_iff`, since multiplying the
eigenvalues `e^{iθ₀(i,k)}` by the same `e^{iα} ≠ 0` keeps them distinct), and `g₀⁻¹ t + 1 = g₀⁻¹ (t + g₀)` is invertible because
`det(e^{iα} D_i + B_i) = P_i(e^{iα}) ≠ 0`. By `exists_unitaryCayleyChart_eq`, `t` is a chart
value at `g₀`. With `isRegularPoint_unitaryCayleyChart_iff` and `ae_eval_ofReal_ne_zero` this
gives the nullness of the zero set of `unitaryCayleySingularPoly ι n p g₀`.

**Main theorem.** `IsExpLieAlgebra.exists_isChartDensity_leftJacobian` (module
`Langlands.Geometry.Manifold.LinearLieGroup.HaarPullback`, applied with
`isExpLieAlgebra_unitaryLie`) gives, for each `g`, an open neighbourhood `V_g ⊆` chart domain of
`0` on which `μG (Ψ_g '' S) = ∫⁻_S ofReal(κ |J_g|)` for measurable `S ⊆ V_g` on which the chart
`Ψ_g = unitaryCayleyChart ι n p g` is injective. The open sets `O_g = interior (Ψ_g '' V_g)`
contain `g` and cover `G`; as `G` is second countable, countably many `O_g` cover it
(`TopologicalSpace.isOpen_iUnion_countable`). The singular points of `O_g` lie in
`Ψ_g '' (V_g ∩ Z_g)`, where `Z_g` is the (closed) zero set of the singular polynomial, and that
image has measure `∫⁻_{V_g ∩ Z_g} … = 0` because `Z_g` is Lebesgue-null. A countable union of null
sets is null (`measure_biUnion_null_iff`).
