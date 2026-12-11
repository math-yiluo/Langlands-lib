# The group of the Harris division datum at the real place, in the archimedean charts

The module `Langlands.Shimura.Unitary.HarrisClozelRealPlaceCharts` (namespace
`Langlands.Shimura.HarrisClozel`) writes the real points of the group `G_ℚ` of units of the Harris
division datum, and of its unitary group `G₀`, as products over the real places of `E` of the
matrix groups that appear in the Library's real-place inputs (module
`Shimura/Unitary/HarrisClozelRealPlaceInputs`). It is the real-place analogue of the
decomposition at a prime in the module `HarrisClozelRationalPlaceProduct`.

## Setting

`D : CentralSimpleUnitaryData E F A n` is a Harris division datum: `E` totally real, `F / E` a
CM quadratic extension, `A` a central division algebra over `F` with an involution of the second
kind. `GQ = divisionRationalGroup D` is the group scheme over `ℚ` of units of `A`, and
`G₀ = D.rationalUnitaryGroupScheme` its unitary group. `C : HarrisSignatureCharts
D.toSecondKindInvolution n Φ` are the Library's archimedean charts (module
`Shimura/Unitary/HarrisLevels`): for each real place `τ : E →+* ℝ` an `ℝ`-algebra isomorphism
`C.equiv τ : ℝ ⊗_{E,τ} A ≃ M_n(ℂ)`, carrying the involution to `X ↦ J X^* J` with `J` the
signature matrix of `(n - 1, 1)` at the distinguished place `C.distinguished` and of `(n, 0)`
elsewhere, and the centre `F` to scalars through `Φ τ`. `C.realMatrixEquiv D.totallyRealBasis :
ℝ ⊗_ℚ A ≃ Π_τ M_n(ℂ)` is the Library's assembled isomorphism (module
`Shimura/Unitary/RealSplitting`).

`ClozelRealPlace.MatrixAlgebra n` is the one-factor matrix algebra `Unit → M_n(ℂ)` and
`ClozelRealPlace.ComplexGroup n` its group of units `GL_n(ℂ)`. `ℝ ⊗_ℚ A` carries its topology
as a finite-dimensional real vector space, and `G_ℚ(ℝ)` the topology of the Library's affine
points.

## Definitions

- `realFactorInvolution D C τ`: the involution `X ↦ J X^* J` of `Unit → M_n(ℂ)`, with `J` the
  signature matrix of `(n - 1, 1)` if `τ = C.distinguished` and of `(n, 0)` otherwise (the
  Library's `signatureAdjoint`, through `AlgebraInvolution.pi`).
- `realFactorsAlgEquiv D C : ℝ ⊗_ℚ A ≃ₐ[ℝ] Π_τ (Unit → M_n(ℂ))`: `C.realMatrixEquiv
  D.totallyRealBasis` followed in each factor by `M_n(ℂ) ≃ (Unit → M_n(ℂ))`.
- `realFactorsMulEquiv D C`: the same map as an isomorphism of topological monoids.
- `realCompletionPointsEquiv D : G_ℚ(ℚ_∞) ≃ₜ* G_ℚ(ℝ)`: change of coefficients along the
  Library's identification `AdelicWeilRestriction.realRatCompletion : ℝ ≃ ℚ_∞` of the completion
  of `ℚ` at its infinite place with `ℝ`.
- `realFactorsEquiv D C : G_ℚ(ℚ_∞) ≃ₜ* Π_τ GL_n(ℂ)`: `realCompletionPointsEquiv`, the
  coordinates `G_ℚ(ℝ) ≃ (ℝ ⊗_ℚ A)ˣ` of the Library's `FiniteAlgebraUnits`, the units of
  `realFactorsMulEquiv`, and `(Π_τ M_τ)ˣ ≃ Π_τ M_τˣ`.
- `realFactorPoint D C a τ`: the component at `τ` of the image of the point `1 ⊗ a` of
  `G_ℚ(ℚ_∞)`, for `a : Aˣ`.
- `realFactorsFinEquiv D C s : G_ℚ(ℚ_∞) ≃ₜ* Π_{i < m} GL_n(ℂ)` for an enumeration
  `s : Fin m ≃ (E →+* ℝ)`: `realFactorsEquiv` reindexed along `s`.
- `realFactorsUnitaryEquiv D C s : G₀(ℚ_∞) ≃ₜ* Π_{i < m} U_{s i}`, with `U_τ` the unitary group
  `(realFactorInvolution D C τ).unitary`: `realFactorsFinEquiv` restricted to the fixed points of
  the twists (the module's `fixedPointsContinuousEquiv` of `HarrisClozelRationalPlaceProduct`).

## Results

- `realFactorInvolution_apply`: `realFactorInvolution D C τ X () = J * star (X ()) * J` with the
  signature matrix `J` above.
- `realFactorInvolution_distinguished`: at `C.distinguished` the factor involution is
  `ClozelRealPlace.noncompactInvolution n`.
- `realFactorInvolution_of_ne`: at `τ ≠ C.distinguished` it is
  `ClozelRealPlace.compactInvolution n`.
- `realFactorsAlgEquiv_apply`: the components of `realFactorsAlgEquiv` are those of
  `C.realMatrixEquiv`.
- `realFactorsAlgEquiv_involution`: `realFactorsAlgEquiv` carries the scalar extension to `ℝ` of
  the involution of `D` to the factor involutions.
- `realFactorsEquiv_val`: the matrix of `realFactorsEquiv D C x τ` is the image under
  `realFactorsAlgEquiv` of the coordinates of `x` in `ℚ_∞ ⊗_ℚ A`, carried to `ℝ ⊗_ℚ A`.
- `realFactorsEquiv_twist`: `realFactorsEquiv` carries the twist of `G_ℚ(ℚ_∞)` (the Library's
  `divisionRationalLocalTwist`) to the twists `g ↦ σ_τ(g)⁻¹` of the factors,
  `σ_τ = realFactorInvolution D C τ`.
- `realFactorsEquiv_point`: the matrix of the component at `τ` of the image of `1 ⊗ a` is
  `C.equiv τ (1 ⊗ a)`.
- `isRegular_realFactorPoint`: if `a` is regular (`JacquetLanglands.IsRegular F A a`: separable
  reduced characteristic polynomial over `F`), each `realFactorPoint D C a τ` has separable
  characteristic polynomial (`ClozelRealPlace.IsRegular`). The characteristic polynomial of
  `C.equiv τ (1 ⊗ a)` is the reduced characteristic polynomial of `a` mapped along `Φ τ`
  (the Library's `FiniteUnitary.reducedCharpoly_eq_of_centerCompatibleChart`), and the map of a
  separable polynomial is separable.
- `realFactorTwist_involutive`, `realFactorTwist_unitary`, `exists_realFactorUnitary_eq`: the
  twist of a factor is involutive and its fixed points are exactly the points of `U_τ`.
- `realFactorTwist_point`: for `a` in the unitary group of `D`, every `realFactorPoint D C a τ`
  is fixed by the twist (from `realFactorsEquiv_twist` and the Library's
  `divisionRationalLocalTwist_localPoint`).
- `commute_realFactorPoint`: for `a` regular, elements of `GL_n(ℂ)` that commute with
  `realFactorPoint D C a τ` commute with each other. This is the Library's
  `commute_of_commute_divisionRationalLocalPoint` carried along `realFactorsEquiv` and restricted
  to one factor.
- `realFactorsFinEquiv_apply`, `realFactorsFinEquiv_twist`, `realFactorsFinEquiv_point`: the
  reindexed decomposition has components `realFactorsEquiv D C x (s i)`, carries the twist to the
  product of the factor twists (`piTwist`) and the point `1 ⊗ a` to `i ↦ realFactorPoint D C a
  (s i)`.
- `realFactorsUnitaryEquiv_apply`: the component at `i` of the image of `u ∈ G₀(ℚ_∞)` is the
  component of `realFactorsFinEquiv` of the image of `u` in `G_ℚ(ℚ_∞)`.

## Proof

- `realCompletionPointsEquiv` composes the affine point maps of `realRatCompletion` and its
  inverse; the two composites are identities because the composites of the algebra maps are
  (`GroupScheme.affinePointMap_comp`, `GroupScheme.affinePointMap_id`). Continuity is the
  Library's `continuous_affinePointMap` for the two continuous coefficient maps.
- `realFactorsEquiv_val` follows from the naturality of the coordinates
  (`FiniteAlgebraUnits.affinePointsEquiv_naturality`).
- `realFactorsEquiv_twist`: in coordinates the twist is `x ↦ σ(x⁻¹)` for the scalar extension of
  the involution (`affinePointsEquiv_divisionRationalLocalTwist`); it commutes with the change of
  coefficients (`AlgebraInvolution.changeCoefficients_involution`) and is carried to the factor
  involutions by `realFactorsAlgEquiv_involution`, which is the Library's
  `realMatrixEquiv_involution` for the charts.
- `realFactorsEquiv_point` combines `realFactorsEquiv_val`, the coordinates of the point `1 ⊗ a`
  (`coe_affinePointsEquiv_divisionRationalLocalPoint`) and the Library's
  `HarrisSignatureCharts.realMatrixEquiv_tmul`.
- `realFactorsUnitaryEquiv` and `realFactorsUnitaryEquiv_apply` apply
  `fixedPointsContinuousEquiv` to `realFactorsFinEquiv`, with the closed embedding of `G₀(ℚ_∞)`
  into `G_ℚ(ℚ_∞)` and the description of its image as the fixed points of the twist from the
  Library (`exists_unitaryDivisionInclusion_eq_of_twist`,
  `divisionRationalLocalTwist_unitaryDivisionInclusion`).

## Origin

Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de
GL(n)*, Publ. Math. IHÉS 73 (1991), Section 4.3 (printed p. 122) sets up the twisted trace formula
for the group of units of the division algebra and its unitary group, whose archimedean factors
are `GL_n(ℂ)` at each real place of the totally real field. Hypothèse 5.1 (Section 5, printed
pp. 130-131) fixes the signatures: the involution is positive at every real place except one,
where it is conjugate to `X ↦ J X^* J` with `J = diag(1, …, 1, -1)` for an isomorphism with
`M_n(ℂ)`. The Library's `HarrisSignatureCharts` are the formal charts of this situation. The
module is internal bookkeeping that transports the Library's statements at the real place of `ℚ`
to these factors; Clozel does not state it separately.

## Scope

- Only the real place of `ℚ`; the decomposition at a prime is in `HarrisClozelRationalPlaceProduct`.
- The factors are indexed by the real places of `E` (or an enumeration of them); no ordering is
  chosen.
- `realFactorsUnitaryEquiv` is a topological group isomorphism; measures are not discussed.
