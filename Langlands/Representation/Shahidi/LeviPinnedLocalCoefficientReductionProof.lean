import Langlands.Representation.Shahidi.LeviLocalCoefficientCharacterChange
import Langlands.Representation.Shahidi.LeviPinnedLocalCoefficientMeasure
import Langlands.Representation.RankinSelberg.StableTwist.JPSSStability
import Langlands.Representation.RankinSelberg.UniformRankOneTwistProof
import Langlands.Representation.Smooth.Contragredient.GelfandKazhdanProof

/-! # The self-dual normalization of Shahidi's local coefficient -/

noncomputable section

namespace Langlands.Shahidi

open GeneralLinear Whittaker HarmonicAnalysis MeasureTheory RankinSelberg
  LocalFactor.PadicAbelian LocalCoefficientCharacterChange
open scoped NNReal

universe uF uV

section CharacterChange

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "td" => F.canonicalTopologicalData
private local instance : TopologicalSpace F.Carrier := (td).topology
private local instance : ValuativeRel F.Carrier := (td).valuativeRel
private local instance : IsNonarchimedeanLocalField F.Carrier := (td).localField
private local instance : SecondCountableTopology F.Carrier := (td).secondCountableTopology
private local instance : SigmaCompactSpace F.Carrier := (td).sigmaCompactSpace
private local instance : MeasurableSpace F.Carrier := borel F.Carrier
private local instance : BorelSpace F.Carrier := ⟨rfl⟩

private theorem sqrtScale_inv (a : F.Carrierˣ) (N : ℕ) :
    ((sqrtNormalizedAbs F a ^ N : ℝ≥0) : ℂ)⁻¹ =
      (((td).normalizedAbs (a : F.Carrier) : ℝ) : ℂ) ^ (-(N : ℂ) / 2) := by
  have hpos : (0 : ℝ) < (sqrtNormalizedAbs F a : ℝ) := by
    exact_mod_cast sqrtNormalizedAbs_pos F a
  have habs : 0 < (td).normalizedAbs (a : F.Carrier) := by
    rw [← sqrtNormalizedAbs_sq F a]
    exact pow_pos hpos _
  rw [NNReal.coe_pow, ofReal_pow_eq_exp hpos, ← Complex.exp_neg, ofReal_cpow_eq_exp habs,
    ← sqrtNormalizedAbs_sq F a, Real.log_pow]
  congr 1
  push_cast
  ring

private theorem fixedMeasureMonomial_smul_sqrt (m n : ℕ) (ω₁ ω₂ : F.Carrierˣ →* ℂˣ)
    (a : F.Carrierˣ) :
    ((sqrtNormalizedAbs F a ^ ((n + 1) * (m + 1)) : ℝ≥0) : ℂ)⁻¹ •
      fixedMeasureMonomial F m n ω₁ ω₂ a = gammaCharacterChangeMonomial F m n ω₁ ω₂⁻¹ a := by
  rw [Nat.mul_comm (n + 1), sqrtScale_inv F, Algebra.smul_def]
  unfold fixedMeasureMonomial gammaCharacterChangeMonomial
  rw [coe_rationalEpsilonMonomial, ← mul_assoc, ← map_mul]
  congr 1
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
    MonoidHom.inv_apply, inv_pow]
  ac_rfl

variable {m n : ℕ} {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup V₂] [Module ℂ V₂]
  (π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂)
  (ω₂ : F.Carrierˣ →* ℂˣ)
  (ψ : UnitaryAdditiveCharacter F.Carrier) (ν : SelfDualHaar F.canonicalTopologicalData ψ)
  (a : F.Carrierˣ) (ν' : SelfDualHaar F.canonicalTopologicalData (ψ.scale a))

set_option maxHeartbeats 800000 in
private theorem comparison_characterChange
    (hπ₁ : IsGeneric ψ m π₁) (hπ₂ : IsGeneric ψ n π₂)
    (hω₂ : Classification.HasGLCentralCharacter F.Carrier (n + 1) π₂ ω₂)
    (hCompare : IsLeviLocalCoefficientGammaComparison F ψ ν π₁ π₂ ω₂
      (rectangularMeasure ν.val (n + 1) (m + 1)) (rectangularMeasure ν.val (n + 1) (m + 1))
      (rectangularMeasure ν.val (m + 1) (n + 1))) :
    IsLeviLocalCoefficientGammaComparison F (ψ.scale a) ν' π₁ π₂ ω₂
      (rectangularMeasure ν'.val (n + 1) (m + 1)) (rectangularMeasure ν'.val (n + 1) (m + 1))
      (rectangularMeasure ν'.val (m + 1) (n + 1)) := by
  obtain ⟨ω₁, hω₁⟩ := RankinSelberg.UniformRankOneTwist.exists_hasGLCentralCharacter F π₁
    hπ₁.2.1 hπ₁.1
  obtain ⟨E, hE⟩ := gelfandKazhdanContragredient p ‹Fact p.Prime› F n V₂ π₂ hπ₂.2.1 hπ₂.1
  let πd := smoothContragredient π₂
  let e : (inverseTransposePullback π₂).Equiv πd := Representation.Equiv.mk E (by
    intro g
    apply LinearMap.ext
    intro v
    exact hE g v)
  have hgen : IsGeneric ψ n πd := by
    have hinv := HighlyRamified.isGeneric_inverseTransposePullback F ψ π₂ hπ₂
    have hinv' := ((td).isGeneric_iff_character (inverseTransposePullback π₂) (ψ.scale (-1)) ψ).mp hinv
    exact (Whittaker.isGeneric_iff_of_equiv ψ n e).mp hinv'
  have hωd : Classification.HasGLCentralCharacter F.Carrier (n + 1) πd ω₂⁻¹ := by
    intro b v
    obtain ⟨x, rfl⟩ := E.surjective v
    have hωinv := Classification.hasGLCentralCharacter_comp_inverseTranspose hω₂
    let scalar := Matrix.GeneralLinearGroup.scalar (Fin (n + 1)) b
    have hb := hωinv b x
    change π₂ (inverseTranspose (n + 1) F.Carrier scalar) x = _ at hb
    have hAct : πd scalar (E x) = E (π₂ (inverseTranspose (n + 1) F.Carrier scalar) x) :=
      (hE scalar x).symm
    have hCentral : E (π₂ (inverseTranspose (n + 1) F.Carrier scalar) x) =
        ((ω₂⁻¹ b : ℂˣ) : ℂ) • E x := by rw [hb, map_smul]
    exact hAct.trans hCentral
  obtain ⟨C, G, hC, hG, heq⟩ := hCompare
  let G' := genericSymmetricGammaFactor F (ψ.scale a) ν'.val ν'.property π₁ πd
    (((td).isGeneric_iff_character π₁ ψ (ψ.scale a)).mp hπ₁)
    (((td).isGeneric_iff_character πd ψ (ψ.scale a)).mp hgen)
  have hG' : IsPadicSymmetricGammaFactor F (ψ.scale a) ν'.val π₁ πd G' :=
    genericSymmetricGammaFactor_isPadic F (ψ.scale a) ν'.val ν'.property π₁ πd _ _
  have hg := genericGamma_characterChange ψ ν a ν' π₁ πd ω₁ ω₂⁻¹ hπ₁ hgen hω₁ hωd hG hG'
  have hCchange := leviShahidiLocalCoefficient_change F π₁ π₂ ω₁ ω₂ ψ a _ _ _
    hω₁ hω₂ hπ₁.2.1.1 hπ₂.2.1.1 hC
  let κ := sqrtNormalizedAbs F a ^ ((n + 1) * (m + 1))
  have hκ : κ ≠ 0 := pow_ne_zero _ (sqrtNormalizedAbs_pos F a).ne'
  have hMeasures : ν'.val.measure = sqrtNormalizedAbs F a • ν.val.measure :=
    congrArg AdditiveHaarMeasure.measure (SelfDualHaar.val_eq_scale F ψ a ν ν')
  have hfront : rectangularMeasure ν'.val (n + 1) (m + 1) =
      κ • rectangularMeasure ν.val (n + 1) (m + 1) :=
    rectangularMeasure_eq_smul _ hMeasures _ _
  have hback : rectangularMeasure ν'.val (m + 1) (n + 1) =
      κ • rectangularMeasure ν.val (m + 1) (n + 1) := by
    unfold κ
    rw [Nat.mul_comm (n + 1)]
    exact rectangularMeasure_eq_smul _ hMeasures _ _
  have hC' := leviShahidiLocalCoefficient_smul_measure F π₁ π₂ hCchange hκ hκ
  rw [← hfront, ← hback] at hC'
  refine ⟨_, G', hC', hG', ?_⟩
  rw [hg, ← fixedMeasureMonomial_smul_sqrt F, heq]
  simp only [κ, Algebra.smul_def]
  ring

end CharacterChange

/-- The uniform comparison and one evaluation for each pair of ranks imply the
comparison with self-dual measures for every nontrivial unitary additive character. -/
theorem leviPinnedLocalCoefficientReduction : LeviPinnedLocalCoefficientReductionStatement.{uF, uV} := by
  intro hUniform hEvaluation p _ F ψ ν m n V₁ V₂ _ _ _ _ π₁ π₂ h₁ h₂ ω hω
  let T := F.canonicalTopologicalData
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  obtain ⟨ψ₀, a, hzero, rfl⟩ := RankinSelberg.StableTwist.exists_conductorZero_scale F ψ
  obtain ⟨_, hSelfDual⟩ := padicSelfDualMeasureExists F T
  obtain ⟨μ₀, hμ₀⟩ := hSelfDual ψ₀
  let ν₀ : SelfDualHaar T ψ₀ := ⟨μ₀, hμ₀⟩
  have h₁₀ := (T.isGeneric_iff_character π₁ ψ₀ (ψ₀.scale a)).mpr h₁
  have h₂₀ := (T.isGeneric_iff_character π₂ ψ₀ (ψ₀.scale a)).mpr h₂
  exact comparison_characterChange F π₁ π₂ ω ψ₀ ν₀ a ν h₁₀ h₂₀ hω
    (leviPinnedLocalCoefficient_conductorZero F hUniform hEvaluation ψ₀ ν₀ hzero m n π₁ π₂ h₁₀ h₂₀ ω hω)

end Langlands.Shahidi
