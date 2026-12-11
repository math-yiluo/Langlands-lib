import Langlands.BaseChange.Unitary.SimilitudeOrbitalDescent.RadicalLayers
import Langlands.Analysis.Local.TwistedConjugationFiltration
import Langlands.Analysis.Local.VectorFiltrationHaarModulusProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalMinimalModulusDeterminant
import Langlands.BaseChange.GeneralLinearActualModulus
import Langlands.BaseChange.WeylHaarScaling

/-! # Haar measure on the parabolic radical under conjugation by the Levi

For an element `x` of a standard Levi, the action of `x` on the parabolic radical is computed
layer by layer through the block-distance filtration. The parabolic modulus of `x` is the
product over the layers of `|det Ad(x)|`, and the twisted conjugation `u ↦ (x⁻¹ u x)⁻¹ u`
scales Haar measure by the inverse of the product `J(x)` of `|det(1 - Ad(x⁻¹))|`. The relative
discriminant of `x` is the parabolic modulus times `J(x)²`. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Filter Topology
open scoped NNReal ENNReal

namespace Langlands.BaseChange.Unitary

universe u v r

namespace SimilitudeModel

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (C : SimilitudeModel.{u, v} F n) (P : StandardLeviShape C.unitary)
  [FiniteDimensional F C.unitary.R]

/-- The Haar character of a topological automorphism does not depend on the choice of Borel
measurable structure. -/
theorem mulEquivHaarChar_congr_borel {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] {m₁ m₂ : MeasurableSpace H}
    (h₁ : @BorelSpace H _ m₁) (h₂ : @BorelSpace H _ m₂) (φ : H ≃ₜ* H) :
    @mulEquivHaarChar H _ _ m₁ h₁ _ _ φ = @mulEquivHaarChar H _ _ m₂ h₂ _ _ φ := by
  obtain rfl : m₁ = m₂ := h₁.measurable_eq.trans h₂.measurable_eq.symm
  rfl

/-! ### Linear maps of a layer in coordinates -/

/-- A linear endomorphism of the `r`-th skew-adjoint layer in the coordinates of its basis. -/
def layerMatrixMap (r : ℕ) (T : C.skewLayer P r →ₗ[F] C.skewLayer P r) :
    (Fin (C.layerDim P r) → F) →ₗ[F] (Fin (C.layerDim P r) → F) :=
  (C.layerBasis P r).equivFun.toLinearMap ∘ₗ T ∘ₗ (C.layerBasis P r).equivFun.symm.toLinearMap

omit [CharZero F] [ValuativeRel F] [IsNonarchimedeanLocalField F] [NeZero n] in
theorem det_layerMatrixMap (r : ℕ) (T : C.skewLayer P r →ₗ[F] C.skewLayer P r) :
    LinearMap.det (C.layerMatrixMap P r T) = LinearMap.det T :=
  LinearMap.det_conj T (C.layerBasis P r).equivFun

/-- The coordinate form of an invertible endomorphism of a layer. -/
def layerMatrixEquiv (r : ℕ) (T : C.skewLayer P r →ₗ[F] C.skewLayer P r)
    (hT : LinearMap.det T ≠ 0) : (Fin (C.layerDim P r) → F) ≃ₗ[F] (Fin (C.layerDim P r) → F) :=
  LinearMap.equivOfIsUnitDet (f := C.layerMatrixMap P r T)
    (isUnit_iff_ne_zero.mpr (by rwa [C.det_layerMatrixMap]))

omit [CharZero F] [ValuativeRel F] [IsNonarchimedeanLocalField F] [NeZero n] in
theorem layerMatrixEquiv_apply (r : ℕ) (T : C.skewLayer P r →ₗ[F] C.skewLayer P r)
    (hT : LinearMap.det T ≠ 0) (v : Fin (C.layerDim P r) → F) :
    C.layerMatrixEquiv P r T hT v =
      (C.layerBasis P r).equivFun (T ((C.layerBasis P r).equivFun.symm v)) := by
  rw [layerMatrixEquiv, LinearMap.equivOfIsUnitDet_apply]
  rfl

omit [CharZero F] [ValuativeRel F] [IsNonarchimedeanLocalField F] [NeZero n] in
theorem det_layerMatrixEquiv (r : ℕ) (T : C.skewLayer P r →ₗ[F] C.skewLayer P r)
    (hT : LinearMap.det T ≠ 0) :
    (LinearEquiv.det (C.layerMatrixEquiv P r T hT) : F) = LinearMap.det T := by
  rw [layerMatrixEquiv, LinearEquiv.coe_det, LinearMap.coe_equivOfIsUnitDet,
    C.det_layerMatrixMap]

omit [CharZero F] [NeZero n] [FiniteDimensional F C.unitary.R] in
theorem coe_distribHaarChar (a : Fˣ) :
    ((distribHaarChar F a : ℝ≥0) : ℝ) = (LocalFieldData.ofInstances F).normalizedAbs (a : F) := by
  rw [HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue,
    GeneralLinearActual.normalizedAbs_ofInstances]

/-! ### The modulus and the Jacobian factor -/

/-- The product over the layers of `|det Ad(x)|`. -/
def layerModulus (x : C.standardLevi P) : ℝ≥0 :=
  ∏ r ∈ Finset.range n, residueAbsoluteNNReal F (LinearMap.det (C.layerConj P x r))

/-- The product over the layers of `|det(1 - Ad(x⁻¹))|`. -/
def radicalJacobian (x : C.standardLevi P) : ℝ≥0 :=
  ∏ r ∈ Finset.range n,
    residueAbsoluteNNReal F (LinearMap.det (LinearMap.id - C.layerConj P x⁻¹ r))

omit [CharZero F] [NeZero n] [FiniteDimensional F C.unitary.R] in
theorem coe_residueAbsoluteNNReal (a : F) :
    ((residueAbsoluteNNReal F a : ℝ≥0) : ℝ) = (LocalFieldData.ofInstances F).normalizedAbs a := by
  rw [GeneralLinearActual.normalizedAbs_ofInstances]
  rfl

omit [CharZero F] [NeZero n] [FiniteDimensional F C.unitary.R] in
theorem distribHaarChar_eq_residueAbsoluteNNReal (a : Fˣ) :
    distribHaarChar F a = residueAbsoluteNNReal F (a : F) :=
  NNReal.eq ((coe_distribHaarChar a).trans (coe_residueAbsoluteNNReal (a : F)).symm)

omit [CharZero F] in
/-- Layer coordinates of a conjugate, for conjugation as a map of the filtration step. -/
theorem layerCoord_normalizerConj (r : ℕ) (x : C.standardLevi P)
    (hx : x.val ∈ Subgroup.normalizer (C.radicalFiltration P r : Set C.G))
    (g : C.radicalFiltration P r) :
    C.layerCoord P r (HaarModulus.normalizerConj (C.radicalFiltration P r) ⟨x.val, hx⟩ g) =
      (C.layerBasis P r).equivFun
        (C.layerConj P x r ((C.layerBasis P r).equivFun.symm (C.layerCoord P r g))) := by
  have hmem : x.val * g.val * x.val⁻¹ ∈ C.radicalFiltration P r :=
    (Subgroup.mem_normalizer_iff.mp hx g.val).mp g.2
  have e : HaarModulus.normalizerConj (C.radicalFiltration P r) ⟨x.val, hx⟩ g =
      ⟨x.val * g.val * x.val⁻¹, hmem⟩ :=
    Subtype.ext (HaarModulus.normalizerConj_apply _ _ _)
  rw [e]
  exact C.layerCoord_conj P r x g hmem

omit [CharZero F] [FiniteDimensional F C.unitary.R] in
/-- The parabolic modulus is the Haar character of conjugation in the sense of
`HaarModulus.closedNormalizerCharacter`. -/
theorem parabolicModulus_eq_closedNormalizerCharacter (m : C.standardLevi P) :
    C.parabolicModulus P m = (HaarModulus.closedNormalizerCharacter (C.parabolicRadical P)
      (C.isClosed_parabolicRadical P)
      ⟨m.val, C.mem_normalizer_parabolicRadical P m.property⟩ : ℝ≥0) := by
  have : LocallyCompactSpace (C.parabolicRadical P) :=
    (C.isClosed_parabolicRadical P).locallyCompactSpace
  rw [C.parabolicModulus_eq, HaarModulus.closedNormalizerCharacter_eq,
    HaarModulus.normalizerCharacter_apply]
  exact mulEquivHaarChar_congr_borel _ _ _

/-- The parabolic modulus of a standard Levi element is the product over the layers of the
absolute determinants of its adjoint action. -/
theorem parabolicModulus_eq_layerModulus (y : Fˣ)
    (hy : Tendsto (fun k : ℕ => C.scalar ((y ^ k : Fˣ) : F)) atTop (𝓝 0))
    (x : C.standardLevi P) : C.parabolicModulus P x = C.layerModulus P x := by
  have hU := C.isClosed_parabolicRadical P
  have hcover : ∀ u : C.parabolicRadical P, ∃ K : OpenSubgroup (C.parabolicRadical P),
      IsCompact (K : Set (C.parabolicRadical P)) ∧ u ∈ K := by
    rw [← C.radicalFiltration_zero P]
    exact C.exists_isCompact_openSubgroup P y hy
  let L : ∀ r, (Fin (C.layerDim P r) → F) ≃ₗ[F] (Fin (C.layerDim P r) → F) := fun r =>
    C.layerMatrixEquiv P r (C.layerConj P x r) (C.det_layerConj_ne_zero P x r)
  have key : (HaarModulus.closedNormalizerCharacter (C.parabolicRadical P) hU
      ⟨x.val, C.mem_normalizer_parabolicRadical P x.property⟩ : ℝ≥0) =
      ∏ r ∈ Finset.range n, distribHaarChar F (LinearEquiv.det (L r)) := by
    refine HaarModulus.VectorFiltration.vectorFiltrationHaarModulus F (C.parabolicRadical P) hU
      hcover ⟨x.val, C.mem_normalizer_parabolicRadical P x.property⟩ n (C.radicalFiltration P)
      (C.radicalFiltration_zero P)
      (C.radicalFiltration_eq_bot P) (fun r _ => C.radicalFiltration_anti P (Nat.le_succ r))
      (fun r _ => C.mem_normalizer_radicalFiltration P x.property r) (C.layerDim P)
      (C.layerCoord P) (fun r _ => C.layerCoord_mul P r)
      (fun r _ => C.layerCoord_eq_zero_iff P r) (fun r _ => C.continuous_layerCoord P r)
      (fun r _ => C.isOpenMap_layerCoord P r) (fun r _ => C.layerCoord_surjective P r) L ?_
    intro r _ g h hh
    have e : h = HaarModulus.normalizerConj (C.radicalFiltration P r)
        ⟨x.val, C.mem_normalizer_radicalFiltration P x.property r⟩ g := by
      apply Subtype.ext
      rw [HaarModulus.normalizerConj_apply]
      exact hh
    rw [e, C.layerCoord_normalizerConj P r x]
    exact (C.layerMatrixEquiv_apply P r (C.layerConj P x r) (C.det_layerConj_ne_zero P x r)
      _).symm
  rw [C.parabolicModulus_eq_closedNormalizerCharacter, key, layerModulus]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [distribHaarChar_eq_residueAbsoluteNNReal, C.det_layerMatrixEquiv]

omit [NeZero n] in
/-- The relative discriminant of a standard Levi element factors as the parabolic modulus
times the square of the radical Jacobian. -/
theorem relativeDiscriminantAbs_eq_mul
    (he : ∃ a : C.M, C.unitary.coefficientConjugation a ≠ a) (x : C.standardLevi P) :
    C.relativeDiscriminantAbs P x =
      (C.layerModulus P x : ℝ) * (C.radicalJacobian P x : ℝ) ^ 2 := by
  have hneg : residueAbsoluteNNReal F (-1) = 1 := NNReal.eq (by
    rw [coe_residueAbsoluteNNReal, GeneralLinearActual.normalizedAbs_ofInstances,
      AbsoluteValue.map_neg, map_one, NNReal.coe_one])
  have h : residueAbsoluteNNReal F (LinearMap.det (C.discOperator P x.val)) =
      (C.layerModulus P x * C.radicalJacobian P x ^ 2) ^ 2 := by
    rw [C.det_discOperator P he x, map_mul, map_pow, hneg, one_pow, one_mul, map_prod,
      layerModulus, radicalJacobian]
    simp only [map_mul, map_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow, mul_pow, ← pow_mul]
  rw [C.relativeDiscriminantAbs_eq, ← coe_residueAbsoluteNNReal, h, NNReal.coe_pow,
    Real.sqrt_sq (NNReal.coe_nonneg _), NNReal.coe_mul, NNReal.coe_pow]

omit [CharZero F] [ValuativeRel F] [IsNonarchimedeanLocalField F] [NeZero n]
  [FiniteDimensional F C.unitary.R] in
theorem layerConj_mul (x y : C.standardLevi P) (r : ℕ) :
    C.layerConj P (x * y) r = C.layerConj P x r ∘ₗ C.layerConj P y r := by
  apply LinearMap.ext
  intro Y
  apply Subtype.ext
  rw [LinearMap.comp_apply, C.layerConj_apply, C.layerConj_apply, C.layerConj_apply,
    Subgroup.coe_mul, map_mul, C.conjLinear_mul, LinearMap.comp_apply]

omit [CharZero F] [ValuativeRel F] [IsNonarchimedeanLocalField F] [NeZero n]
  [FiniteDimensional F C.unitary.R] in
theorem layerConj_one (r : ℕ) : C.layerConj P 1 r = LinearMap.id := by
  apply LinearMap.ext
  intro Y
  apply Subtype.ext
  rw [C.layerConj_apply, OneMemClass.coe_one, map_one, C.conjLinear_one, LinearMap.id_apply,
    LinearMap.id_apply]

omit [CharZero F] [ValuativeRel F] [IsNonarchimedeanLocalField F] [NeZero n]
  [FiniteDimensional F C.unitary.R] in
theorem det_layerConj_inv_mul_det (a : C.standardLevi P) (r : ℕ) :
    LinearMap.det (C.layerConj P a⁻¹ r) * LinearMap.det (C.layerConj P a r) = 1 := by
  rw [← LinearMap.det_comp, ← C.layerConj_mul, inv_mul_cancel, C.layerConj_one,
    LinearMap.det_id]

omit [CharZero F] [ValuativeRel F] [IsNonarchimedeanLocalField F] [NeZero n]
  [FiniteDimensional F C.unitary.R] in
/-- The adjoint action on a layer has a conjugation-invariant determinant. -/
theorem det_layerConj_conj (a x : C.standardLevi P) (r : ℕ) :
    LinearMap.det (C.layerConj P (a⁻¹ * x * a) r) = LinearMap.det (C.layerConj P x r) := by
  have h1 := C.det_layerConj_inv_mul_det P a r
  rw [C.layerConj_mul, C.layerConj_mul, LinearMap.det_comp, LinearMap.det_comp]
  linear_combination LinearMap.det (C.layerConj P x r) * h1

omit [CharZero F] [ValuativeRel F] [IsNonarchimedeanLocalField F] [NeZero n]
  [FiniteDimensional F C.unitary.R] in
/-- The determinant of `1 - Ad(x⁻¹)` on a layer is invariant under conjugation of `x`. -/
theorem det_id_sub_layerConj_conj (a x : C.standardLevi P) (r : ℕ) :
    LinearMap.det (LinearMap.id - C.layerConj P (a⁻¹ * x * a)⁻¹ r) =
      LinearMap.det (LinearMap.id - C.layerConj P x⁻¹ r) := by
  have h1 := C.det_layerConj_inv_mul_det P a r
  have hinv : (a⁻¹ * x * a)⁻¹ = a⁻¹ * (x⁻¹ * a) := by group
  have hc : C.layerConj P a⁻¹ r ∘ₗ ((LinearMap.id - C.layerConj P x⁻¹ r) ∘ₗ
      C.layerConj P a r) = LinearMap.id - C.layerConj P (a⁻¹ * x * a)⁻¹ r := by
    rw [LinearMap.sub_comp, LinearMap.id_comp, LinearMap.comp_sub, ← C.layerConj_mul,
      ← C.layerConj_mul, ← C.layerConj_mul, inv_mul_cancel, C.layerConj_one, hinv]
  rw [← hc, LinearMap.det_comp, LinearMap.det_comp]
  linear_combination LinearMap.det (LinearMap.id - C.layerConj P x⁻¹ r) * h1

omit [NeZero n] in
/-- The relative discriminant is invariant under conjugation in the standard Levi. -/
theorem relativeDiscriminantAbs_conj
    (he : ∃ a : C.M, C.unitary.coefficientConjugation a ≠ a) (a x : C.standardLevi P) :
    C.relativeDiscriminantAbs P (a⁻¹ * x * a) = C.relativeDiscriminantAbs P x := by
  have hL : C.layerModulus P (a⁻¹ * x * a) = C.layerModulus P x :=
    Finset.prod_congr rfl fun r _ => by rw [C.det_layerConj_conj]
  have hJ : C.radicalJacobian P (a⁻¹ * x * a) = C.radicalJacobian P x :=
    Finset.prod_congr rfl fun r _ => by rw [C.det_id_sub_layerConj_conj]
  rw [C.relativeDiscriminantAbs_eq_mul P he, C.relativeDiscriminantAbs_eq_mul P he, hL, hJ]

attribute [local instance] HaarModulus.subgroupMeasurableSpace HaarModulus.subgroupBorelSpace

/-- The twisted conjugation `u ↦ (x⁻¹ u x)⁻¹ u` on the parabolic radical scales a Haar measure
by the inverse of `radicalJacobian x`. -/
theorem map_twistedConjugationMap_parabolicRadical (y : Fˣ)
    (hy : Tendsto (fun k : ℕ => C.scalar ((y ^ k : Fˣ) : F)) atTop (𝓝 0))
    (x : C.standardLevi P)
    (hT : ∀ r, LinearMap.det (LinearMap.id - C.layerConj P x⁻¹ r) ≠ 0)
    [mH : MeasurableSpace (C.parabolicRadical P)] [hBH : BorelSpace (C.parabolicRadical P)]
    (μ : Measure (C.parabolicRadical P)) [μ.IsHaarMeasure] :
    μ.map (QuotientIntegration.twistedConjugationMap
        (HaarModulus.normalizerConj (C.parabolicRadical P)
          ⟨(x⁻¹ : C.standardLevi P).val,
            C.mem_normalizer_parabolicRadical P (x⁻¹ : C.standardLevi P).property⟩)) =
      ((C.radicalJacobian P x)⁻¹ : ℝ≥0) • μ := by
  obtain rfl : mH = borel _ := hBH.measurable_eq
  have hcl : IsClosed (C.radicalFiltration P 0 : Set C.G) := by
    rw [C.radicalFiltration_zero P]
    exact C.isClosed_parabolicRadical P
  have : SecondCountableTopology C.G := C.secondCountableTopology_G
  let D : ∀ r, (Fin (C.layerDim P r) → F) ≃ₗ[F] (Fin (C.layerDim P r) → F) := fun r =>
    C.layerMatrixEquiv P r (LinearMap.id - C.layerConj P x⁻¹ r) (hT r)
  have hD (r : ℕ) (v : Fin (C.layerDim P r) → F) : D r v = (C.layerBasis P r).equivFun
      ((LinearMap.id - C.layerConj P x⁻¹ r : C.skewLayer P r →ₗ[F] C.skewLayer P r)
        ((C.layerBasis P r).equivFun.symm v)) :=
    C.layerMatrixEquiv_apply P r _ (hT r) v
  have hdet (r : ℕ) : (LinearEquiv.det (D r) : F) =
      LinearMap.det (LinearMap.id - C.layerConj P x⁻¹ r) :=
    C.det_layerMatrixEquiv P r _ (hT r)
  have key := HaarModulus.VectorFiltration.map_twistedConjugationMap_of_vectorFiltration
    (k := F) n (C.radicalFiltration P) hcl (C.radicalFiltration_eq_bot P)
    (C.exists_isCompact_openSubgroup P y hy)
    (fun r _ => C.radicalFiltration_anti P (Nat.le_succ r)) (x⁻¹ : C.standardLevi P).val
    (fun r _ => C.mem_normalizer_radicalFiltration P (x⁻¹ : C.standardLevi P).property r)
    (C.layerDim P) (C.layerCoord P) (fun r _ => C.layerCoord_mul P r)
    (fun r _ => C.layerCoord_eq_zero_iff P r) (fun r _ => C.continuous_layerCoord P r)
    (fun r _ => C.isOpenMap_layerCoord P r) (fun r _ => C.layerCoord_surjective P r) D
    (fun r _ g => by
      rw [C.layerCoord_normalizerConj P r x⁻¹, hD, LinearMap.sub_apply, LinearMap.id_apply,
        map_sub, LinearEquiv.apply_symm_apply])
  have hfac : HaarModulus.VectorFiltration.displacementFiltrationFactor D 0 n =
      (((C.radicalJacobian P x)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [radicalJacobian, ← Finset.prod_inv_distrib, ENNReal.ofNNReal_finsetProd,
      HaarModulus.VectorFiltration.displacementFiltrationFactor, ← Finset.range_eq_Ico]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [distribHaarChar_eq_residueAbsoluteNNReal, hdet r, ENNReal.coe_inv]
    exact (map_ne_zero _).mpr (hT r)
  suffices h : ∀ (U : Subgroup C.G), C.radicalFiltration P 0 = U →
      ∀ (hxU : (x⁻¹ : C.standardLevi P).val ∈ Subgroup.normalizer (U : Set C.G))
        (ν : Measure U) [ν.IsHaarMeasure],
        ν.map (QuotientIntegration.twistedConjugationMap
          (HaarModulus.normalizerConj U ⟨_, hxU⟩)) = ((C.radicalJacobian P x)⁻¹ : ℝ≥0) • ν from
    h _ (C.radicalFiltration_zero P) _ μ
  intro U hU hxU ν _
  subst hU
  rw [key ν, hfac]
  exact (ENNReal.smul_def _ _).symm

end SimilitudeModel

end Langlands.BaseChange.Unitary
