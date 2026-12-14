import Langlands.Global.CharacterDensity
import Langlands.Global.HermitianLevelSeries

/-! # Constructing the density of Hermitian levels from phase integrals -/
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura NumberField
open scoped TensorProduct

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic
open Langlands.Automorphic.CuspidalWhittaker

variable {r d : ℕ}
private local instance : CompactSpace (AdeleQuotient ℚ) := compactSpace_adeleQuotient ℚ
private local instance : MeasurableSpace (RowQuotient ℚ r) := borel _
private local instance : BorelSpace (RowQuotient ℚ r) := ⟨rfl⟩
private local instance : T2Space (RowQuotient ℚ r) :=
  inferInstanceAs (T2Space (Fin 1 → Fin r → AdeleQuotient ℚ))

local notation "χ" => quotientCharacter ℚ (standardCharacter ℚ) standardCharacter_standard r
local notation "ν" => matrixQuotientHaar ℚ 1 r

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] (σ : AlgebraInvolution ℚ B)
    (a : rationalLevels σ) (c : Basis (Fin r) ℚ (rationalLevels σ))
    (b : Basis (Fin d) ℚ (B × B × B))
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "Z" => ((A × A × A) × (Bf × Bf × Bf))
local notation "μ" => frameHaar b
local notation "Q" => adelicFramePhase σ a
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
private local instance : MeasurableSpace Bf := borel _
private local instance : BorelSpace Bf := ⟨rfl⟩
private local instance : T2Space Af := Shimura.t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ

private def finiteCoordinates : Bf ≃ₜ (Fin (finrank ℚ B) → Af) :=
  let e := ((Module.finBasis ℚ B).baseChange Af).equivFun
  ⟨e.toEquiv, IsModuleTopology.continuous_of_linearMap e.toLinearMap,
    IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap⟩

private local instance : T2Space Bf := (finiteCoordinates (B := B)).symm.t2Space
private local instance : LocallyCompactSpace Bf :=
  (finiteCoordinates (B := B)).isClosedEmbedding.locallyCompactSpace
private local instance : SecondCountableTopology Bf :=
  (finiteCoordinates (B := B)).secondCountableTopology

theorem continuous_frameLevelRow : Continuous (frameLevelRow σ c a) := by
  have hr : Continuous (realFrameValue σ a) := (realFrameValue_smooth σ a).continuous
  have hf := continuous_finiteFrameValue σ a
  have h₁ : Continuous (traceLevelTuple σ c ℝ) := by
    refine continuous_pi fun i => ?_
    exact (IsModuleTopology.continuous_of_linearMap (Langlands.Algebra.regularTrace ℝ A)).comp
      (continuous_const.mul continuous_id)
  have h₂ : Continuous (traceLevelTuple σ c Af) := by
    refine continuous_pi fun i => ?_
    exact (IsModuleTopology.continuous_of_linearMap (Langlands.Algebra.regularTrace Af Bf)).comp
      (continuous_const.mul continuous_id)
  exact (joinRow r).continuous.comp ((h₁.comp hr).prodMap (h₂.comp hf))

theorem continuous_frameLevelClass : Continuous (frameLevelClass σ a c) :=
  (continuous_matrixQuotientMap ℚ r).comp (continuous_frameLevelRow σ a c)

theorem measurable_frameLevelClass : Measurable (frameLevelClass σ a c) :=
  (continuous_frameLevelClass σ a c).measurable

/-- The compact quotient functional attached to an integrable test. -/
def levelFunctional (f : Z → ℂ) (hf : Integrable f μ) : C(RowQuotient ℚ r, ℂ) →L[ℂ] ℂ :=
  weightedImageFunctional μ (frameLevelClass σ a c) (measurable_frameLevelClass σ a c) f hf

/-- The Fourier series of the Hermitian level functional. -/
def frameLevelDensity (f : Z → ℂ) (hf : Integrable f μ) : C(RowQuotient ℚ r, ℂ) :=
  characterDensity χ (levelFunctional σ a c b f hf)

theorem levelFunctional_frequency (f : Z → ℂ) (hf : Integrable f μ) (t : symmetricFrequency σ) :
    levelFunctional σ a c b f hf (star (χ (levelFrequencyRow σ c (frequencyLevel σ t)))) =
      ∫ x, f x * (((Q t x)⁻¹ : Circle) : ℂ) ∂μ := by
  let C₀ := levelFrequencyRow σ c (frequencyLevel σ t)
  change (∫ x, f x * star (χ C₀ (frameLevelClass σ a c x)) ∂μ) = _
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [frameLevelClass, quotientCharacter_mk, C₀, frameLevelRow_character, Circle.coe_inv_eq_conj]
  rfl

variable [Nontrivial B] (hu : ∀ t : rationalLevels σ, t ≠ 0 → IsUnit (t : B))

include hu in
theorem summable_levelFunctional (f : Z → ℂ) (hf : Integrable f μ)
    (hs : Summable fun t => ∫ x, f x * (((Q t x)⁻¹ : Circle) : ℂ) ∂μ) :
    Summable fun i => ‖levelFunctional σ a c b f hf (star (χ i))‖ := by
  let L := levelFunctional σ a c b f hf
  refine Summable.add_compl (s := {0}) (hasSum_singleton 0 (fun i => ‖L (star (χ i))‖)).summable ?_
  apply (nonzeroFrequencyEquiv σ c hu).summable_iff.mp
  exact hs.norm.congr fun t => congrArg norm (levelFunctional_frequency σ a c b f hf t).symm

include hu in
theorem norm_frameLevelDensity_le (f : Z → ℂ) (hf : Integrable f μ)
    (hs : Summable fun t => ∫ x, f x * (((Q t x)⁻¹ : Circle) : ℂ) ∂μ) :
    ‖frameLevelDensity σ a c b f hf‖ ≤ ‖∫ x, f x ∂μ‖ +
      ∑' t, ‖∫ x, f x * (((Q t x)⁻¹ : Circle) : ℂ) ∂μ‖ := by
  let L := levelFunctional σ a c b f hf
  have h := isCharacterFamily_quotientCharacter ℚ (standardCharacter ℚ) standardCharacter_standard r
  have hzero : L (star (χ 0)) = ∫ x, f x ∂μ := by
    rw [h.zero, star_one]
    change (∫ x, f x * (1 : ℂ) ∂μ) = _
    simp
  refine (norm_characterDensity_le χ h L (summable_levelFunctional σ a c b hu f hf hs)).trans ?_
  apply le_of_eq
  apply HasSum.tsum_eq
  rw [← hzero]
  refine HasSum.add_compl (s := {0}) (hasSum_singleton 0 (fun i => ‖L (star (χ i))‖)) ?_
  apply (nonzeroFrequencyEquiv σ c hu).hasSum_iff.mp
  exact hs.norm.hasSum.congr_fun (fun t => congrArg norm (levelFunctional_frequency σ a c b f hf t))

include hu in
theorem isFrameLevelDensity_of_summable (f : Z → ℂ) (hf : Integrable f μ)
    (hs : Summable fun t => ∫ x, f x * (((Q t x)⁻¹ : Circle) : ℂ) ∂μ) :
    IsFrameLevelDensity σ a c b f (frameLevelDensity σ a c b f hf) := by
  have := matrixQuotientHaar_isAddHaarMeasure ℚ 1 r
  intro g
  exact integral_characterDensity χ
    (isCharacterFamily_quotientCharacter ℚ (standardCharacter ℚ) standardCharacter_standard r)
    (levelFunctional σ a c b f hf) ν
    (integral_quotientCharacter ℚ (standardCharacter ℚ) standardCharacter_standard r)
    (quotientCharacter_separates ℚ (standardCharacter ℚ) standardCharacter_standard r)
    (summable_levelFunctional σ a c b hu f hf hs) g

include hu in
theorem frameLevelDensity_origin (f : Z → ℂ) (hf : Integrable f μ)
    (hs : Summable fun t => ∫ x, f x * (((Q t x)⁻¹ : Circle) : ℂ) ∂μ) :
    frameLevelDensity σ a c b f hf (matrixQuotientMap 0) = phaseIntegralSeries μ Q f :=
  (phaseIntegralSeries_eq_levelDensity σ a c b hu f _
    (isFrameLevelDensity_of_summable σ a c b hu f hf hs) hs).symm

end Langlands.Global.WeilSiegel
