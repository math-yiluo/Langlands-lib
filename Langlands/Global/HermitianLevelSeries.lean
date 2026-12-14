import Langlands.Global.HermitianLevelRow
import Langlands.Global.HermitianFramePoisson
import Langlands.Global.PhaseThetaIntegral

/-! # Hermitian level densities on the compact adelic quotient -/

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

variable {B : Type} [Ring B] [Algebra ℚ B] (σ : AlgebraInvolution ℚ B)
    (a : rationalLevels σ) (c : Basis (Fin r) ℚ (rationalLevels σ))
    (b : Basis (Fin d) ℚ (B × B × B))
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "Z" => ((A × A × A) × (Bf × Bf × Bf))
local notation "μ" => frameHaar b
local notation "Q" => adelicFramePhase σ a

private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : MeasurableSpace A := borel _
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : MeasurableSpace Bf := borel _

/-- The level of a triple modulo the rational symmetric levels. -/
def frameLevelClass (x : Z) : RowQuotient ℚ r := matrixQuotientMap (frameLevelRow σ c a x)

/-- A continuous density of the weighted pushforward on the compact quotient,
specified by integration against continuous functions. -/
def IsFrameLevelDensity (f : Z → ℂ) (D : C(RowQuotient ℚ r, ℂ)) : Prop :=
  ∀ g : C(RowQuotient ℚ r, ℂ), (∫ y, D y * g y ∂ν) = ∫ x, f x * g (frameLevelClass σ a c x) ∂μ

theorem levelCoeff_zero (f : Z → ℂ) (D : C(RowQuotient ℚ r, ℂ))
    (hD : IsFrameLevelDensity σ a c b f D) : EqualAnalytic.fourierCoeff ν χ D 0 = ∫ x, f x ∂μ := by
  have hz := (isCharacterFamily_quotientCharacter ℚ (standardCharacter ℚ) standardCharacter_standard r).zero
  simpa only [EqualAnalytic.fourierCoeff, hz, ContinuousMap.one_apply, star_one, mul_one] using hD 1

theorem levelCoeff_frequency (f : Z → ℂ) (D : C(RowQuotient ℚ r, ℂ))
    (hD : IsFrameLevelDensity σ a c b f D) (t : symmetricFrequency σ) :
    EqualAnalytic.fourierCoeff ν χ D (levelFrequencyRow σ c (frequencyLevel σ t)) =
      ∫ x, f x * (((Q t x)⁻¹ : Circle) : ℂ) ∂μ := by
  let C₀ := levelFrequencyRow σ c (frequencyLevel σ t)
  have he (x : Z) : star (χ C₀ (frameLevelClass σ a c x)) = (((Q t x)⁻¹ : Circle) : ℂ) := by
    rw [frameLevelClass, quotientCharacter_mk, show C₀ = levelFrequencyRow σ c (frequencyLevel σ t) from rfl,
      frameLevelRow_character, Circle.coe_inv_eq_conj]
    rfl
  simpa only [EqualAnalytic.fourierCoeff, ContinuousMap.star_apply, he] using hD (star (χ C₀))

variable [Nontrivial B] (hu : ∀ t : rationalLevels σ, t ≠ 0 → IsUnit (t : B))

include hu in
theorem hasSum_levelCoeff (f : Z → ℂ) (D : C(RowQuotient ℚ r, ℂ))
    (hD : IsFrameLevelDensity σ a c b f D)
    (hs : Summable fun t => ∫ x, f x * (((Q t x)⁻¹ : Circle) : ℂ) ∂μ) :
    HasSum (EqualAnalytic.fourierCoeff ν χ D) (phaseIntegralSeries μ Q f) := by
  rw [phaseIntegralSeries, ← levelCoeff_zero σ a c b f D hD]
  refine HasSum.add_compl (s := {0}) (hasSum_singleton 0 _) ?_
  apply (nonzeroFrequencyEquiv σ c hu).hasSum_iff.mp
  exact hs.hasSum.congr_fun (fun t => levelCoeff_frequency σ a c b f D hD t)

include hu in
/-- The sum of the phase integrals including the zero frequency is the
value at the origin of the continuous level density. -/
theorem phaseIntegralSeries_eq_levelDensity (f : Z → ℂ) (D : C(RowQuotient ℚ r, ℂ))
    (hD : IsFrameLevelDensity σ a c b f D)
    (hs : Summable fun t => ∫ x, f x * (((Q t x)⁻¹ : Circle) : ℂ) ∂μ) :
    phaseIntegralSeries μ Q f = D (matrixQuotientMap 0) := by
  have := matrixQuotientHaar_isAddHaarMeasure ℚ 1 r
  have h := hasSum_levelCoeff σ a c b hu f D hD hs
  have hi := hasSum_fourierCoeff ν
    (isCharacterFamily_quotientCharacter ℚ (standardCharacter ℚ) standardCharacter_standard r)
    (quotientCharacter_separates ℚ (standardCharacter ℚ) standardCharacter_standard r)
    (integral_quotientCharacter ℚ (standardCharacter ℚ) standardCharacter_standard r)
    D h.summable.norm (matrixQuotientMap 0)
  have h0 (C₀ : RatRow ℚ r) : χ C₀ (matrixQuotientMap 0) = 1 := by
    rw [quotientCharacter_mk]
    simp [pairingCharacter]
  simp only [h0, mul_one] at hi
  exact h.unique hi

end Langlands.Global.WeilSiegel
