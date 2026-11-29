import Langlands.Global.AdelicInducedInnerProductGramCoordinateProof

/-! # The inner product `(·,·)_P` under a change of coordinates of `𝔞_P^*`

Lapid's pairing `(φ, ψ)_P` is on `A_M P(F) U(𝔸) \ G(𝔸)` with Iwasawa-compatible Haar measures
(Lapid 2011, §2, p. 311). The integral `inducedInnerProduct K hKc p l μM e β φ ψ` uses `K` and
the Levi quotient `M(F) \ M(𝔸)` in Iwasawa coordinates. It averages over the split component
with `β(y(H_P(m)))`, where `y` gives the coordinates dual to the basis `e` of `𝔞_P^*` and
`∫ β(y) dy = 1`. Split-component equivariance makes the modulus-corrected product invariant
under `A_M`. With compatible Haar measures and `dy` on `𝔞_P`, the average gives the pairing
on Lapid's quotient. Replacing `e` with `e ∘ A` changes the dual coordinates by the transpose
of `A`, so their Lebesgue measure scales by `|det A|` and the pairing scales by `|det A|⁻¹`.

* `parameterCoordinates_trans`: the coordinates dual to `e ∘ A` are `Aᵀ` applied to those dual
  to `e`.
* `kernel_splitComponent_mul`: on `a x` with `a` in the positive split component and `x` of
  norm one, the integrand of `(φ, ψ)_P` is `β(y(a))` times the unweighted integrand at `x`.
* `inducedInnerProduct_trans`: for a rational Levi and continuous, left `M(F)`-invariant,
  split-component-equivariant `φ, ψ`,
  `inducedInnerProduct … (e ∘ A) β' φ ψ = |det A|⁻¹ • inducedInnerProduct … e β φ ψ` when
  `∫ β = ∫ β' = 1`.
* `inducedInnerProduct_trans_of_squareIntegrable`: the same for `φ, ψ ∈ A^2_P`.

The proof follows the diagonal computation of `InducedInnerProductGram.kernel_self_data`: write
`M(𝔸) = A × M(𝔸)¹` and integrate over the fundamental domain `A × D¹` of `M(F)`
(`InducedInnerProductGram.integral_rationalQuotient_haar`); the inner integral is
`c (∫_A β(y(a)) da) (∫_{D¹} δ_P(x)⁻¹ φ(x k) conj ψ(x k) dx)`. The coordinates `y` identify `A`
with `ℝⁿ` (`InducedInnerProductGram.torusCoordinateHomeomorph`), so the image of Haar measure
is an additive Haar measure `μ₀`; then `∫_A β'(Aᵀ y(a)) da = |det A|⁻¹ ∫ β' dμ₀` and
`∫ β' dμ₀ = ∫ β dμ₀` as `μ₀` is a multiple of Lebesgue measure. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct
open scoped CategoryTheory.MonObj TensorProduct ENNReal NNReal

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Langlands.Global.InducedInnerProductCoordinates

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints
  InducedInnerProductSesquilinear InducedInnerProductGram

section Coordinates

variable {F : Type} [Field F] [NumberField F] {P : GroupScheme (Spec (CommRingCat.of F))}

/-- The coordinates dual to the basis `e ∘ A` are the transpose of `A` applied to the
coordinates dual to `e`. -/
theorem parameterCoordinates_trans {n : ℕ} (A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P) (H : RealCharacterDual F P) :
    parameterCoordinates F P (A.trans e) H =
      Matrix.toLin' (Matrix.transpose (LinearMap.toMatrix' (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))))
        (parameterCoordinates F P e H) := by
  funext j
  have hA : A (Pi.single j 1) = ∑ i, A (Pi.single j 1) i • (Pi.single i 1 : Fin n → ℝ) := by
    conv_lhs => rw [← (Pi.basisFun ℝ (Fin n)).sum_repr (A (Pi.single j 1))]
    simp only [Pi.basisFun_repr, Pi.basisFun_apply]
  simp only [parameterCoordinates, LinearEquiv.trans_apply, Matrix.toLin'_apply, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply, LinearMap.toMatrix'_apply, LinearEquiv.coe_coe]
  conv_lhs => rw [hA]
  rw [map_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- The determinant of the transpose map is that of `A`. -/
theorem det_transpose_toLin' {n : ℕ} (A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) :
    LinearMap.det
        (Matrix.toLin' (Matrix.transpose (LinearMap.toMatrix' (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))))) =
      LinearMap.det (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) := by
  rw [LinearMap.det_toLin', Matrix.det_transpose, LinearMap.det_toMatrix']

end Coordinates

section Haar

/-- Integrals against an additive Haar measure on `ℝⁿ` of two functions with the same
Lebesgue integral agree. -/
theorem integral_addHaar_eq_of_integral_eq {n : ℕ} (μ₀ : Measure (Fin n → ℝ))
    [μ₀.IsAddHaarMeasure] {β β' : (Fin n → ℝ) → ℝ} (h : ∫ y, β y = ∫ y, β' y) :
    ∫ y, β y ∂μ₀ = ∫ y, β' y ∂μ₀ := by
  rw [Measure.isAddLeftInvariant_eq_smul μ₀ volume, integral_smul_nnreal_measure,
    integral_smul_nnreal_measure, h]

/-- Linear change of variables for an additive Haar measure on `ℝⁿ`. -/
theorem integral_comp_linearMap_addHaar {n : ℕ} (μ₀ : Measure (Fin n → ℝ))
    [μ₀.IsAddHaarMeasure] (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (hL : LinearMap.det L ≠ 0)
    {β : (Fin n → ℝ) → ℝ} (hβ : Continuous β) :
    ∫ y, β (L y) ∂μ₀ = |LinearMap.det L|⁻¹ * ∫ y, β y ∂μ₀ := by
  rw [← integral_map L.continuous_of_finiteDimensional.aemeasurable hβ.aestronglyMeasurable,
    Measure.map_linearMap_addHaar_eq_smul_addHaar μ₀ hL, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, abs_inv]

end Haar

section Kernel

open PositiveRealTorus RestrictionSplitCentre

variable {F : Type} [Field F] [NumberField F]
  {G P M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {p : P ⟶ G} {l : M ⟶ P} {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P)
  (β : (Fin n → ℝ) → ℝ)

/-- On `a x` with `a` in the canonical split component and `x` of norm one, the integrand
`β(y(m)) δ_P(m)⁻¹ φ(m g) conj ψ(m g)` of `(φ, ψ)_P` is `β(y(a))` times
`δ_P(x)⁻¹ φ(x g) conj ψ(x g)`. -/
theorem kernel_splitComponent_mul {φ ψ : AdelicGroupPoints F G → ℂ}
    (hφ : IsSplitComponentEquivariant p l φ) (hψ : IsSplitComponentEquivariant p l ψ)
    {a : AdelicGroupPoints F M} (ha : a ∈ canonicalSubgroup F M) (g : AdelicGroupPoints F G)
    {x : AdelicGroupPoints F M} (hx : x ∈ normOneSubgroup F M) :
    kernel p l e β φ ψ g (a * x) =
      (β (parameterCoordinates F P e (characterLog F P (map F M P l a))) : ℂ) *
        (parameterPower F P (-modulusParameter F P) (map F M P l x) *
          φ (map F P G p (map F M P l x) * g) *
          (starRingEnd ℂ) (ψ (map F P G p (map F M P l x) * g))) := by
  have hpt : map F P G p (map F M P l (a * x)) * g =
      map F P G p (map F M P l a) * (map F P G p (map F M P l x) * g) := by
    rw [map_mul, map_mul, mul_assoc]
  have h1 := norm_modulus_mul_sq F P (map F M P l a)
  have key : parameterPower F P (-modulusParameter F P) (map F M P l a) *
      (parameterPower F P (halfModulusParameter F P) (map F M P l a) *
        (starRingEnd ℂ) (parameterPower F P (halfModulusParameter F P) (map F M P l a))) = 1 := by
    rw [Complex.mul_conj', ← ofReal_norm_parameterPower_neg_modulusParameter]
    exact_mod_cast h1
  simp only [InducedInnerProductSesquilinear.kernel, InducedInnerProductSesquilinear.weight]
  rw [hpt, hφ a ha, hψ a ha, characterLog_map_mul_normOne l hx a, map_mul (map F M P l) a x,
    parameterPower_mul, map_mul]
  linear_combination (β (parameterCoordinates F P e (characterLog F P (map F M P l a))) : ℂ) *
    (parameterPower F P (-modulusParameter F P) (map F M P l x) *
      φ (map F P G p (map F M P l x) * g) *
      (starRingEnd ℂ) (ψ (map F P G p (map F M P l x) * g))) * key

end Kernel

section Main

open PositiveRealTorus RestrictionSplitCentre

variable {F : Type} [Field F] [NumberField F]
  {G P M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {p : P ⟶ G} {l : M ⟶ P}

/-- **Change of coordinates in `(·,·)_P`.** For a rational Levi `l`, a Haar measure `μM`, and
continuous `φ, ψ` that are left invariant under the image of `M(F)` and equivariant under the
canonical split component, replacing the basis `e` of `𝔞_P^*` by `e ∘ A` multiplies the inner
product by `|det A|⁻¹`, for any weights `β, β'` with `∫ β = ∫ β' = 1`. -/
theorem inducedInnerProduct_trans (K : Subgroup (AdelicGroupPoints F G))
    (hKc : IsCompact (K : Set (AdelicGroupPoints F G)))
    (μM : Measure (AdelicGroupPoints F M)) [μM.IsHaarMeasure]
    (hl : IsRationalLeviSubgroup l) {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P)
    (A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) {β β' : (Fin n → ℝ) → ℝ} (hβc : Continuous β)
    (hβ'c : Continuous β') (hβ1 : ∫ y, β y = 1) (hβ'1 : ∫ y, β' y = 1)
    {φ ψ : AdelicGroupPoints F G → ℂ} (hφc : Continuous φ)
    (hφinv : IsLeftInvariantUnder F G (parabolicLeviRationalImage F p l) φ)
    (hφeq : IsSplitComponentEquivariant p l φ) (hψc : Continuous ψ)
    (hψinv : IsLeftInvariantUnder F G (parabolicLeviRationalImage F p l) ψ)
    (hψeq : IsSplitComponentEquivariant p l ψ) :
    inducedInnerProduct K hKc p l μM (A.trans e) β' φ ψ =
      ((|LinearMap.det (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))|⁻¹ : ℝ) : ℂ) *
        inducedInnerProduct K hKc p l μM e β φ ψ := by
  have hM : IsConnectedReductive M := hl.isConnectedReductive
  have hs₀ := isSplitComponent_canonicalComponent F M
  have hi := canonical_characterRestrict_injective F M centralSplitTorusCharacter hM
  have := canonical_finiteIndex F M hM
  obtain ⟨I, hIfin, ⟨e₀⟩⟩ := hs₀.1.1.1
  have hc : IsCentral (canonicalComponent F M) := hs₀.1.2
  let := Fintype.ofFinite I
  set T := canonicalTorus F M
  set Ac := canonicalComponent F M
  set νA := normalizedPositiveHaarMeasure F M T Ac hi I e₀ hc
  set c := Measure.haarScalarFactor μM (Measure.haar : Measure (AdelicGroupPoints F M))
  have hν : LeftCosetSpace.discreteQuotientMeasure (AdelicGroupPoints.rationalSubgroup F M)
      (isDiscrete_rationalSubgroup F M) μM =
      c • LeftCosetSpace.discreteQuotientMeasure (AdelicGroupPoints.rationalSubgroup F M)
        (isDiscrete_rationalSubgroup F M) Measure.haar := by
    have hμ : μM = c • (Measure.haar : Measure (AdelicGroupPoints F M)) :=
      Measure.isMulLeftInvariant_eq_smul μM Measure.haar
    rw [hμ]
    unfold LeftCosetSpace.discreteQuotientMeasure LeftCosetSpace.quotientMeasure
    rw [Measure.restrict_smul, Measure.map_smul _ (LeftCosetSpace.measurable_mk _).aemeasurable]
  -- the unweighted integrand on the norm-one part
  set w : AdelicGroupPoints F G → normOneSubgroup F M → ℂ := fun g x =>
    parameterPower F P (-modulusParameter F P) (map F M P l x) *
      φ (map F P G p (map F M P l x) * g) *
      (starRingEnd ℂ) (ψ (map F P G p (map F M P l x) * g)) with hw
  have hfac : ∀ (e₁ : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P) (β₁ : (Fin n → ℝ) → ℝ),
      Continuous β₁ → ∀ g : AdelicGroupPoints F G,
      ∫ q : RationalQuotient F M, kernel p l e₁ β₁ φ ψ g q.out
          ∂(LeftCosetSpace.discreteQuotientMeasure (AdelicGroupPoints.rationalSubgroup F M)
            (isDiscrete_rationalSubgroup F M) μM) =
        ((c : ℝ) : ℂ) * ((∫ a, β₁ (parameterCoordinates F P e₁ (characterLog F P
            (map F M P l (positivePointMap F M T Ac a)))) ∂νA : ℝ) : ℂ) *
          ∫ x in normOneDomain (M := M), w g x ∂Measure.haar := by
    intro e₁ β₁ hβ₁ g
    have hf : ∀ a (x : normOneSubgroup F M),
        kernel p l e₁ β₁ φ ψ g (positivePointMap F M T Ac a * x) =
          ((β₁ (parameterCoordinates F P e₁ (characterLog F P
            (map F M P l (positivePointMap F M T Ac a)))) : ℝ) : ℂ) * w g x :=
      fun a x => kernel_splitComponent_mul e₁ β₁ hφeq hψeq
        (mem_canonicalSubgroup_positivePointMap a) g x.property
    have hfinv : ∀ x ∈ AdelicGroupPoints.rationalSubgroup F M, ∀ m,
        kernel p l e₁ β₁ φ ψ g (x * m) = kernel p l e₁ β₁ φ ψ g m :=
      fun x hx m => kernel_rational_mul e₁ β₁ hφinv hψinv hx g m
    have hfc : Continuous (fun m => kernel p l e₁ β₁ φ ψ g m) :=
      continuous_kernel p l e₁ β₁ (ξ := fun _ : AdelicGroupPoints F M => g) (τ := id)
        continuous_const continuous_id hβ₁ hφc hψc
    rw [hν, integral_smul_nnreal_measure,
      integral_rationalQuotient_haar T Ac hi I e₀ hc _ _ (w g) hf hfinv hfc,
      integral_complex_ofReal, NNReal.smul_def, Complex.real_smul]
    ring
  -- the weight integrals
  have hB : ∫ a, β' (parameterCoordinates F P (A.trans e) (characterLog F P
        (map F M P l (positivePointMap F M T Ac a)))) ∂νA =
      |LinearMap.det (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))|⁻¹ *
        ∫ a, β (parameterCoordinates F P e (characterLog F P
          (map F M P l (positivePointMap F M T Ac a)))) ∂νA := by
    let := positiveIsTopologicalGroup F T I e₀
    have := normalizedPositiveHaarMeasure_isHaarMeasure F M T Ac hi I e₀ hc
    set Y := torusCoordinateHomeomorph l e T Ac hi I e₀ hl
    have hYa := torusCoordinateHomeomorph_apply l e T Ac hi I e₀ hl
    have := isAddHaarMeasure_map_of_map_mul νA Y (torusCoordinateHomeomorph_mul l e T Ac hi I e₀ hl)
    set L := Matrix.toLin' (Matrix.transpose (LinearMap.toMatrix' (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))) with hLdef
    have hdet : LinearMap.det L ≠ 0 := by
      rw [hLdef, det_transpose_toLin']
      exact (LinearEquiv.isUnit_det' A).ne_zero
    have hmap : ∀ f₀ : (Fin n → ℝ) → ℝ, ∫ a, f₀ (Y a) ∂νA = ∫ y, f₀ y ∂(Measure.map Y νA) :=
      fun f₀ => (integral_map_equiv Y.toMeasurableEquiv f₀).symm
    have h1 : ∫ a, β' (parameterCoordinates F P (A.trans e) (characterLog F P
        (map F M P l (positivePointMap F M T Ac a)))) ∂νA = ∫ a, (fun y => β' (L y)) (Y a) ∂νA := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
      simp only [parameterCoordinates_trans, hLdef]
      rw [show Y a = _ from hYa a]
    have h2 : ∫ a, β (parameterCoordinates F P e (characterLog F P
        (map F M P l (positivePointMap F M T Ac a)))) ∂νA = ∫ a, β (Y a) ∂νA := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
      exact congrArg β (hYa a).symm
    rw [h1, h2, hmap (fun y => β' (L y)), hmap β, integral_comp_linearMap_addHaar _ L hdet hβ'c, hLdef,
      det_transpose_toLin', integral_addHaar_eq_of_integral_eq _ (hβ'1.trans hβ1.symm)]
  rw [inducedInnerProduct_eq_kernel, inducedInnerProduct_eq_kernel]
  simp_rw [hfac _ _ hβ'c, hfac _ _ hβc]
  rw [integral_const_mul, integral_const_mul, hB]
  push_cast
  ring

/-- **Change of coordinates in `(·,·)_P` on `A^2_P`.** For `φ, ψ ∈ A^2_P`, a rational Levi and
a Haar measure `μM`, `(φ, ψ)_P` for the basis `e ∘ A` of `𝔞_P^*` is `|det A|⁻¹` times
`(φ, ψ)_P` for `e`, for any weights `β, β'` with `∫ β = ∫ β' = 1`. -/
theorem inducedInnerProduct_trans_of_squareIntegrable {U : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine U.X.left] {iU : U ⟶ P} (K : Subgroup (AdelicGroupPoints F G))
    (hKc : IsCompact (K : Set (AdelicGroupPoints F G))) {N d : ℕ}
    (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth)
    (μM : Measure (AdelicGroupPoints F M)) [μM.IsHaarMeasure]
    (hl : IsRationalLeviSubgroup l) {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P)
    (A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) {β β' : (Fin n → ℝ) → ℝ} (hβc : Continuous β)
    (hβ'c : Continuous β') (hβ1 : ∫ y, β y = 1) (hβ'1 : ∫ y, β' y = 1)
    {φ ψ : AdelicGroupPoints F G → ℂ}
    (hφ : IsSquareIntegrableInducedForm K hKc rho hsmooth hcalc p iU l φ)
    (hψ : IsSquareIntegrableInducedForm K hKc rho hsmooth hcalc p iU l ψ) :
    inducedInnerProduct K hKc p l μM (A.trans e) β' φ ψ =
      ((|LinearMap.det (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))|⁻¹ : ℝ) : ℂ) *
        inducedInnerProduct K hKc p l μM e β φ ψ :=
  inducedInnerProduct_trans K hKc μM hl e A hβc hβ'c hβ1 hβ'1 hφ.1.2.1.1
    (fun y hy g => hφ.1.1 y (Subgroup.mem_sup_right hy) g) hφ.2.1 hψ.1.2.1.1
    (fun y hy g => hψ.1.1 y (Subgroup.mem_sup_right hy) g) hψ.2.1

end Main

end Langlands.Global.InducedInnerProductCoordinates
