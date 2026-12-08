import Langlands.Representation.Shahidi.NestedLeviJacquetIntegrands
import Langlands.Representation.Shahidi.LeviIntegralFubini
import Langlands.Representation.NormalizedIntertwining.CocycleShahidiJacquet

/-!
# A normalizing test for three-block Jacquet integrals

A compact cutoff in each of the two left-associated rectangles gives an
integrable joint scalar integrand of integral one. Its iterated stabilized
value is one for any inner and outer functionals satisfying the normalized
Jacquet integral relations.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shahidi

open GeneralLinear Whittaker HarmonicAnalysis MeasureTheory RankinSelberg

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) {a b c : ℕ}

local instance nestedJacquetTestTopologicalSpace : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
local instance nestedJacquetTestValuativeRel : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
local instance nestedJacquetTestIsNonarchimedeanLocalField : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField
local instance nestedJacquetTestT2Space : T2Space F.Carrier := F.canonicalTopologicalData.fieldT2
local instance nestedJacquetTestSecondCountableTopology : SecondCountableTopology F.Carrier := F.canonicalTopologicalData.secondCountableTopology
local instance nestedJacquetTestSigmaCompactSpace : SigmaCompactSpace F.Carrier := F.canonicalTopologicalData.sigmaCompactSpace
local instance nestedJacquetTestMeasurableSpace : MeasurableSpace F.Carrier := borel _
local instance nestedJacquetTestBorelSpace : BorelSpace F.Carrier := ⟨rfl⟩

variable {V₁ V₂ V₃ : Type (max uF uV)}
  [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  [AddCommGroup V₃] [Module ℂ V₃]
variable (π₁ : Representation ℂ (GeneralLinear (a + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear (b + 1) F.Carrier) V₂)
  (π₃ : Representation ℂ (GeneralLinear (c + 1) F.Carrier) V₃)
variable (ψ : UnitaryAdditiveCharacter F.Carrier) (ν : AdditiveHaarMeasure F.Carrier)
  (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (ℓ₂ : V₂ →ₗ[ℂ] ℂ) (ℓ₃ : V₃ →ₗ[ℂ] ℂ)

local notation "π₁₂" => twoBlockInduced F a b π₁ π₂

set_option maxHeartbeats 1200000 in
/-- There is a left-associated section on which the joint Jacquet integrand
is integrable and has normalized integral one. -/
theorem exists_leftNestedJacquetIntegrand_integral_one
    (hπ₁ : IsSmooth π₁) (hπ₂ : IsSmooth π₂) (hπ₃ : IsSmooth π₃)
    (hℓ₁ : ℓ₁ ≠ 0) (hℓ₂ : ℓ₂ ≠ 0) (hℓ₃ : ℓ₃ ≠ 0) :
    ∃ f : TwoBlockInducedCarrier F (a + 1 + b) c π₁₂ π₃,
      let μ := (rectangularMeasure ν (c + 1) ((a + 1) + (b + 1))).prod
        (rectangularMeasure ν (b + 1) (a + 1))
      let φ := fun yz => leftNestedJacquetIntegrand.{uF, uV} F π₁ π₂ π₃ ψ ℓ₁ ℓ₂ ℓ₃ f yz.1 yz.2
      Integrable φ μ ∧ ∫ yz, φ yz ∂μ = 1 := by
  let μI := rectangularMeasure ν (b + 1) (a + 1)
  let μO := rectangularMeasure ν (c + 1) ((a + 1) + (b + 1))
  obtain ⟨ΨI, _, hΨI⟩ := NormalizedIntertwining.exists_normalizedShahidiCellCutoff a b ψ μI
  obtain ⟨ΨO, _, hΨO⟩ :=
    NormalizedIntertwining.exists_normalizedShahidiCellCutoff (a + 1 + b) c ψ μO
  obtain ⟨v₁, hv₁⟩ := (LinearMap.surjective_iff_ne_zero.mpr hℓ₁) 1
  obtain ⟨v₂, hv₂⟩ := (LinearMap.surjective_iff_ne_zero.mpr hℓ₂) 1
  obtain ⟨v₃, hv₃⟩ := (LinearMap.surjective_iff_ne_zero.mpr hℓ₃) 1
  obtain ⟨fI, _, hfI⟩ := twoBlockCellSection p F a b π₁ π₂ hπ₁ hπ₂ ΨI (pairTensor v₁ v₂)
  have hπ₁₂ : IsSmooth π₁₂ :=
    F.canonicalTopologicalData.isSmooth_normalizedProductInduced (twoBlockShape a b) (pairFamily π₁ π₂)
  obtain ⟨fO, _, hfO⟩ := twoBlockCellSection p F (a + 1 + b) c π₁₂ π₃
    hπ₁₂ hπ₃ ΨO (pairTensor fI v₃)
  let φI := fun X => intertwiningJacquetKernel a b ψ X * ΨI X
  let φO := fun Y => intertwiningJacquetKernel (a + 1 + b) c ψ Y * ΨO Y
  have hI : Integrable φI μI :=
    Continuous.integrable_of_hasCompactSupport
      ((continuous_intertwiningJacquetKernel a b ψ).mul ΨI.continuous)
      ΨI.hasCompactSupport.mul_left
  have hO : Integrable φO μO :=
    Continuous.integrable_of_hasCompactSupport
      ((continuous_intertwiningJacquetKernel (a + 1 + b) c ψ).mul ΨO.continuous)
      ΨO.hasCompactSupport.mul_left
  have he (Y Z) : leftNestedJacquetIntegrand.{uF, uV} F π₁ π₂ π₃ ψ ℓ₁ ℓ₂ ℓ₃ fO Y Z =
      φO Y * φI Z := by
    unfold leftNestedJacquetIntegrand
    rw [hfO, map_smul, pairFunctional_pairTensor, LinearMap.comp_apply, twoBlockEvalLinear_apply]
    change _ * _ * (ΨO Y • (pairFunctional ℓ₁ ℓ₂ (twoBlockRestriction F a b π₁ π₂ fI Z) *
      ℓ₃ v₃)) = _
    rw [hfI, map_smul, pairFunctional_pairTensor, hv₁, hv₂, hv₃]
    simp only [mul_one, smul_eq_mul, φI, φO]
    ring
  refine ⟨fO, ?_⟩
  have he' : (fun yz : _ × _ => leftNestedJacquetIntegrand.{uF, uV} F π₁ π₂ π₃ ψ ℓ₁ ℓ₂ ℓ₃ fO yz.1 yz.2) =
      fun yz => φO yz.1 * φI yz.2 := funext fun yz => he yz.1 yz.2
  dsimp only
  rw [he']
  refine ⟨hO.mul_prod hI, ?_⟩
  rw [integral_prod_mul]
  change (∫ Y, φO Y ∂μO) * (∫ Z, φI Z ∂μI) = 1
  rw [show (∫ Y, φO Y ∂μO) = 1 from hΨO, show (∫ Z, φI Z ∂μI) = 1 from hΨI, mul_one]

end Langlands.Shahidi
