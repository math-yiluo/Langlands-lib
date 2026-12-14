import Langlands.Representation.Shahidi.LeviCoefficientFirstTwist
import Langlands.Representation.Shahidi.AdjacentUnitaryUniform
import Langlands.Representation.Shahidi.EqualRankSupercuspidalUniform

/-! # The uniform adjacent comparison for generic supercuspidals -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis LocalFactor.PadicAbelian MeasureTheory RankinSelberg Whittaker

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel _
private local instance glTopologicalGroup (d : ℕ) :
    IsTopologicalGroup (GeneralLinear d F.Carrier) := (T).generalLinearTopologicalGroup d

private theorem determinantComplexPower_scalar_neg_one (d : ℕ) (u : ℂ) :
    (T).determinantComplexPower d u (GeneralLinear.scalar (-1)) = 1 := by
  have hord : (T).ord (-1 : F.Carrier) = 0 := by
    have h := (T).ord_mul (x := (-1 : F.Carrier)) (y := (-1 : F.Carrier)) (by simp) (by simp)
    rw [neg_mul_neg, one_mul, (T).ord_one] at h
    omega
  have hAbs : (T).normalizedAbsUnits (-1) = 1 := by
    apply Units.ext
    apply NNReal.eq
    rw [(T).normalizedAbsUnits_coe]
    change (T).normalizedAbs (-1 : F.Carrier) = 1
    rw [(T).normalizedAbs_of_ne_zero (by simp), hord, neg_zero, zpow_zero]
  apply Units.ext
  rw [(T).determinantComplexPower_apply, (T).determinantNorm_scalar, hAbs]
  simp

private theorem exists_unitary_twist {k : ℕ} (ψ : UnitaryAdditiveCharacter F.Carrier)
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear (k + 1) F.Carrier) V)
    (hπ : IsGeneric ψ k π) (hsc : GeneralLinear.IsSupercuspidal π) :
    ∃ u : ℂ, let τ := twist ((T).determinantComplexPower (k + 1) u) π
             IsGeneric ψ k τ ∧ IsUnitarizable τ ∧ GeneralLinear.IsSupercuspidal τ := by
  obtain ⟨t, ht⟩ := supercuspidalRealUnitarization.{uF, uV} p F T (k + 1) (Nat.succ_pos k)
    V π hπ.1 hsc
  let u := (t : ℂ)
  let χ := (T).determinantComplexPower (k + 1) u
  let z := LocalFactor.spectralParameter (T).residueCardinality (T).residueCardinality_real_pos u
  let χ₀ : Quasicharacter F.Carrier := ⟨(T).unramifiedCharacter z, (T).continuous_unramifiedCharacter z⟩
  refine ⟨u, UniformRankOneTwist.isGeneric_twist F ψ π hπ χ₀, ?_, ?_⟩
  · simpa only [u, (T).determinantComplexPower_ofReal, realPowerTwist] using ht
  · exact (GeneralLinear.isSupercuspidal_twist_iff χ ((T).isOpen_ker_determinantComplexPower (k + 1) u)
      (GeneralLinear.ker_determinant_le_ker_comp ((T).unramifiedCharacter z)) π).mpr hsc

variable (m : ℕ)
local notation "r" => (m + 1)
local notation "d₂" => (1 + m + 1)
local notation "G₁" => GeneralLinear (m + 1) F.Carrier
local notation "G₂" => GeneralLinear (1 + m + 1) F.Carrier
variable (ψ : UnitaryAdditiveCharacter F.Carrier) (μ : SelfDualHaar F.canonicalTopologicalData ψ)

/-- One scalar intertwining Haar measure for all generic
supercuspidal pairs of adjacent ranks, smaller block first. -/
def LeviUniformSupercuspidalAdjacent : Prop :=
  ∃ μI : AdditiveHaarMeasure F.Carrier,
    ∀ {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
      (π₁ : Representation ℂ G₁ V₁) (π₂ : Representation ℂ G₂ V₂),
      IsGeneric ψ m π₁ → IsGeneric ψ (1 + m) π₂ →
      GeneralLinear.IsSupercuspidal π₁ → GeneralLinear.IsSupercuspidal π₂ →
      ∀ ω : F.Carrierˣ →* ℂˣ, Classification.HasGLCentralCharacter F.Carrier d₂ π₂ ω →
        IsLeviLocalCoefficientGammaComparison F ψ μ π₁ π₂ ω
          (rectangularMeasure μI d₂ r) (rectangularMeasure μ.val d₂ r) (rectangularMeasure μ.val r d₂)

set_option maxHeartbeats 5000000 in
/-- The same measures work before unitarizing either block. -/
theorem leviUniformSupercuspidalAdjacent (hψ : (T).additiveConductor ψ = 0) :
    LeviUniformSupercuspidalAdjacent.{uF, uV} F m ψ μ := by
  obtain ⟨μI, hI⟩ := leviUniformUnitarySupercuspidalAdjacent.{uF, uV} F m ψ μ hψ
  refine ⟨μI, ?_⟩
  intro V₁ V₂ _ _ _ _ π₁ π₂ h₁ h₂ hsc₁ hsc₂ ω hω
  obtain ⟨u₁, hτ₁, hu₁, hs₁⟩ := exists_unitary_twist F ψ π₁ h₁ hsc₁
  obtain ⟨u₂, hτ₂, hu₂, hs₂⟩ := exists_unitary_twist F ψ π₂ h₂ hsc₂
  let χ₁ := (T).determinantComplexPower r u₁
  let χ₂ := (T).determinantComplexPower d₂ u₂
  let τ₁ := twist χ₁ π₁
  let τ₂ := twist χ₂ π₂
  let ωτ := ω * χ₂.comp GeneralLinear.scalar
  have hωτ : Classification.HasGLCentralCharacter F.Carrier d₂ τ₂ ωτ :=
    Classification.hasScalarCharacter_twist χ₂ hω
  have hsign : ω (-1) = ωτ (-1) := by
    change ω (-1) = ω (-1) * χ₂ (GeneralLinear.scalar (-1))
    rw [determinantComplexPower_scalar_neg_one F, mul_one]
  have h := hI τ₁ τ₂ hτ₁ hτ₂ hu₁ hu₂ hs₁ hs₂ ωτ hωτ
  have h' := leviLocalCoefficientGammaComparison_twistFirst F τ₁ τ₂ (by omega) ψ μ ωτ _ _ _ (-u₁) h
  rw [(T).determinantComplexPower_neg] at h'
  change IsLeviLocalCoefficientGammaComparison F ψ μ (twist χ₁⁻¹ (twist χ₁ π₁)) τ₂ ωτ _ _ _ at h'
  rw [twist_inv_twist] at h'
  have h'' := leviLocalCoefficientGammaComparison_twistSecond F ψ μ π₁ τ₂ ωτ ω hsign _ _ _ (-u₂) h'
  rw [(T).determinantComplexPower_neg] at h''
  change IsLeviLocalCoefficientGammaComparison F ψ μ π₁ (twist χ₂⁻¹ (twist χ₂ π₂)) ω _ _ _ at h''
  rwa [twist_inv_twist] at h''

end Langlands.Shahidi
