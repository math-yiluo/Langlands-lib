import Langlands.Representation.Shahidi.AdjacentExactNormalization
import Langlands.Representation.Shahidi.AdjacentSupercuspidalUniform
import Langlands.Representation.Shahidi.LeviComparisonReflection
import Langlands.Representation.Shahidi.CoefficientGammaProducts

/-! # Adjacent comparisons with unscaled self-dual measures -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear GodementJacquet GodementJacquet.Padic HarmonicAnalysis
open LocalFactor.PadicAbelian MeasureTheory QuotientIntegration RankinSelberg Whittaker
open scoped NNReal _root_.Topology

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (m : ℕ)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance fieldSecondCountable : SecondCountableTopology F.Carrier :=
  (T).secondCountableTopology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel _
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩
private local instance glLocallyCompact (d : ℕ) :
    LocallyCompactSpace (GeneralLinear d F.Carrier) := (T).generalLinearLocallyCompactSpace d
private local instance glSecondCountable (d : ℕ) :
    SecondCountableTopology (GeneralLinear d F.Carrier) := (T).generalLinearSecondCountableTopology d
private local instance glTopologicalGroup (d : ℕ) :
    IsTopologicalGroup (GeneralLinear d F.Carrier) := (T).generalLinearTopologicalGroup d
private local instance glMeasurable (d : ℕ) : MeasurableSpace (GeneralLinear d F.Carrier) := borel _
private local instance glBorel (d : ℕ) : BorelSpace (GeneralLinear d F.Carrier) := ⟨rfl⟩
private local instance unipotentMeasurable (d : ℕ) :
    MeasurableSpace (upperUnipotent d F.Carrier) := borel _
private local instance unipotentBorel (d : ℕ) :
    BorelSpace (upperUnipotent d F.Carrier) := ⟨rfl⟩
private local instance quotientMeasurable (d : ℕ) :
    MeasurableSpace (LeftQuotient (upperUnipotent d F.Carrier)) := borel _
private local instance quotientBorel (d : ℕ) :
    BorelSpace (LeftQuotient (upperUnipotent d F.Carrier)) := ⟨rfl⟩

local notation "r" => (m + 1)
local notation "d₂" => (1 + m + 1)
local notation "G₁" => GeneralLinear (m + 1) F.Carrier
local notation "G₂" => GeneralLinear (1 + m + 1) F.Carrier
local notation "qF" => PadicField.TopologicalData.residueCardinality T
local notation "abv" => normalizedAbsoluteValue T
local notation "M" => unipotentQuotientHaar F.Carrier m

variable (ψ : UnitaryAdditiveCharacter F.Carrier) (μ : SelfDualHaar F.canonicalTopologicalData ψ)


/-- The comparison at fixed ranks for supercuspidal pairs with the self-dual
measure in all three rectangles. -/
def SelfDualSupercuspidalComparison (n : ℕ) : Prop :=
  ∀ {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    (π₁ : Representation ℂ G₁ V₁) (π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂),
    IsGeneric ψ m π₁ → IsGeneric ψ n π₂ →
    GeneralLinear.IsSupercuspidal π₁ → GeneralLinear.IsSupercuspidal π₂ →
    ∀ ω : F.Carrierˣ →* ℂˣ, Classification.HasGLCentralCharacter F.Carrier (n + 1) π₂ ω →
      IsRectangularLeviGammaComparison F ψ μ μ.val π₁ π₂ ω

set_option maxHeartbeats 1500000 in
private theorem transportEquation {n : ℕ} (h : n = m + 1)
    {V W : Type uV} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V) (τ : Representation ℂ G₁ W)
    (ℓ : glFunctionals ψ n π) (ℓ' : glInverseFunctionals ψ m τ)
    (hℓ : ℓ.val ≠ 0) (hℓ' : ℓ'.val ≠ 0) (Γ : RationalFunctions)
    (hΓ : IsPadicSymmetricGammaFactor F ψ μ.val π τ Γ) :
    ∃ (π' : Representation ℂ (GeneralLinear (m + 1 + 1) F.Carrier) V) (L : glFunctionals ψ r π'),
      (∀ v : V, InducedTailIntermediate.whittakerRankCast ψ h (coefficientMap π ℓ v) ∈ (coefficientModel π' L).toSubmodule) ∧
      UnequalRankGammaEquation (Nat.lt_succ_self m) qF ψ abv M μ.val π' τ L ℓ' Γ := by
  subst n
  have he : IsUnequalRankGammaFactor (Nat.lt_succ_self m) qF ψ abv μ.val π τ Γ := by
    simpa only [IsPadicSymmetricGammaFactor, Nat.le_succ, ite_true, IsPadicPairGammaFactor,
      IsPairGammaFactor, Nat.lt_succ_self, dite_true] using hΓ
  let := unipotentHaar_isMulRightInvariant F.Carrier m
  exact ⟨π, ℓ, fun v => (modelMap π ℓ v).property,
    he.2.2.2 M (unipotentQuotientHaar_isCompatible F.Carrier m) ℓ ℓ' hℓ hℓ'⟩

private theorem cancelSigns (u v k : ℂ) (hu : u ≠ 0) (C R G : RationalFunctions)
    (hC : RatFunc.C (u * k) * C * R = 1) (hG : RatFunc.C (u * v) * G * R = 1) :
    k • C = v • G := by
  have hR : R ≠ 0 := by intro hz; rw [hz, mul_zero] at hC; exact zero_ne_one hC
  have he := mul_right_cancel₀ hR (hC.trans hG.symm)
  rw [map_mul, map_mul, mul_assoc, mul_assoc] at he
  rw [RatFunc.smul_eq_C_mul, RatFunc.smul_eq_C_mul]
  exact mul_left_cancel₀ ((map_ne_zero RatFunc.C).mpr hu) he

set_option maxHeartbeats 11000000 in
set_option maxRecDepth 3800 in
private theorem unitaryAdjacent (hψ : (T).additiveConductor ψ = 0)
    (hnorm : HasExactAdjacentNormalization.{uF, uV} F m ψ μ.val)
    {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    (π₁ : Representation ℂ G₁ V₁) (π₂ : Representation ℂ G₂ V₂)
    (hπ₁ : IsGeneric ψ m π₁) (hπ₂ : IsGeneric ψ (1 + m) π₂)
    (hunit₁ : IsUnitarizable π₁) (hunit₂ : IsUnitarizable π₂)
    (hsc₁ : GeneralLinear.IsSupercuspidal π₁) (hsc₂ : GeneralLinear.IsSupercuspidal π₂)
    (ω₂ : F.Carrierˣ →* ℂˣ) (hω₂ : Classification.HasGLCentralCharacter F.Carrier d₂ π₂ ω₂) :
    IsRectangularLeviGammaComparison F ψ μ μ.val π₁ π₂ ω₂ := by
  obtain ⟨ν, hn⟩ := hnorm
  have hRow := (rowFourierCompatibility ψ μ.val r μ.property).2
  have hK (H : OpenSubgroup G₁) : ∃ J : OpenSubgroup G₁, IsCompact (J : Set G₁) ∧ J ≤ H := by
    obtain ⟨J, hJ, hJH⟩ := (T).generalLinearCompactOpen r (H : Set G₁) (H.isOpen.mem_nhds H.one_mem)
    exact ⟨J, hJ, hJH⟩
  obtain ⟨ω₁, hω₁⟩ := UniformRankOneTwist.exists_hasGLCentralCharacter F π₁ hπ₁.2.1 hπ₁.1
  obtain ⟨Γ, G, hΓ, hG, hprod⟩ := exists_reflectedPairGamma F (1 + m) m π₁ π₂ ψ μ ω₁ ω₂
    (by omega) hπ₁ hπ₂ hω₁ hω₂
  obtain ⟨ℓ₁, hℓ₁⟩ := hπ₁.2.2
  obtain ⟨ℓ₂, hℓ₂⟩ := hπ₂.2.2
  obtain ⟨v₁, hv₁⟩ : ∃ v, ℓ₁.val v ≠ 0 := by by_contra! h; exact hℓ₁ (LinearMap.ext h)
  obtain ⟨v₂, hv₂⟩ : ∃ v, ℓ₂.val v ≠ 0 := by by_contra! h; exact hℓ₂ (LinearMap.ext h)
  obtain ⟨b₁⟩ := hunit₁
  obtain ⟨b₂⟩ := hunit₂
  obtain ⟨c₁, hc₁, hp₁⟩ := supercuspidalWhittakerPairingNormalization.{uF, uV} p F T m
    V₁ π₁ b₁ hπ₁.2.1.1 hsc₁ hπ₁.1 ψ ℓ₁ hℓ₁ (equalRankExchangeUnipotentHaar F μ.val m)
  obtain ⟨c₂, hc₂, hp₂⟩ := supercuspidalWhittakerPairingNormalization.{uF, uV} p F T (1 + m)
    V₂ π₂ b₂ hπ₂.2.1.1 hsc₂ hπ₂.1 ψ ℓ₂ hℓ₂ (equalRankExchangeUnipotentHaar F μ.val (1 + m))
  let β := b₁.rescale c₁ hc₁
  have hW := hasWhittakerCompactScalarCover_of_pairing F (1 + m) π₂ hπ₂.2.1.1 hsc₂ hπ₂.1
    ψ ℓ₂ hℓ₂ (b₂.rescale c₂ hc₂) _ hp₂ v₂
  let L := hermitianDualWhittakerFunctional F m π₁ ψ ℓ₁ β hπ₁.2.1 hK
  have hL : L.val ≠ 0 := by
    intro h
    have hv := hermitianDualWhittakerFunctional_apply F m π₁ ψ ℓ₁ β hπ₁.2.1 hK v₁
    change L.val _ = _ at hv
    rw [h, LinearMap.zero_apply] at hv
    exact ((map_ne_zero (starRingEnd ℂ)).mpr hv₁) hv.symm
  have hfe : HasAdjacentExchangeGamma F m π₁ π₂ ψ μ.val ℓ₁ ℓ₂ β hπ₁.2.1 hK Γ :=
    transportEquation F m ψ μ (Nat.add_comm 1 m) π₂ (smoothContragredient π₁) ℓ₂ L hℓ₂ hL Γ hΓ
  obtain ⟨C, hC⟩ := PadicField.TopologicalData.leviShahidiLocalCoefficientExistence.{uF, uV} T m (1 + m)
    ψ hψ μ.val μ.val μ.val V₁ V₂ π₁ π₂ hπ₁ hπ₂
  have hstab := adjacentStableCoefficient_reflection F m π₁ π₂ ψ μ.val ℓ₁ ℓ₂ β hπ₁.2.1 hK
    hψ ν 1 hn hRow hp₁ hπ₂.2.1.1 hsc₁ hπ₁.1 ω₁ hω₁ Γ hfe v₁ v₂ hv₁ hv₂ hW
    (LocalFactor.residueReflection F) (LocalFactor.coe_residueReflection F) C hC
  rw [show 1 + m + 1 = m + 1 + 1 by omega] at hprod
  have he := cancelSigns _ _ _ (pow_ne_zero _ (ω₁ (-1)).ne_zero) _ _ _ hstab hprod
  refine ⟨C, G, hC, hG, ?_⟩
  simpa only [Complex.ofReal_one, one_smul] using he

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

set_option maxHeartbeats 5000000 in
/-- The exact normalization of the smaller pivot gives the self-dual
comparison for all supercuspidal pairs in these adjacent ranks. -/
theorem selfDualSupercuspidalComparison_adjacent (hψ : (T).additiveConductor ψ = 0)
    (hnorm : HasExactAdjacentNormalization.{uF, uV} F m ψ μ.val) :
    SelfDualSupercuspidalComparison.{uF, uV} F m ψ μ (m + 1) := by
  rw [Nat.add_comm m 1]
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
  have h := unitaryAdjacent F m ψ μ hψ hnorm τ₁ τ₂ hτ₁ hτ₂ hu₁ hu₂ hs₁ hs₂ ωτ hωτ
  have h' := leviLocalCoefficientGammaComparison_twistFirst F τ₁ τ₂ (by omega) ψ μ ωτ _ _ _ (-u₁) h
  rw [(T).determinantComplexPower_neg] at h'
  change IsLeviLocalCoefficientGammaComparison F ψ μ (twist χ₁⁻¹ (twist χ₁ π₁)) τ₂ ωτ _ _ _ at h'
  rw [twist_inv_twist] at h'
  have h'' := leviLocalCoefficientGammaComparison_twistSecond F ψ μ π₁ τ₂ ωτ ω hsign _ _ _ (-u₂) h'
  rw [(T).determinantComplexPower_neg] at h''
  change IsLeviLocalCoefficientGammaComparison F ψ μ π₁ (twist χ₂⁻¹ (twist χ₂ π₂)) ω _ _ _ at h''
  rwa [twist_inv_twist] at h''

open RankinSelberg.DominantRankTransport

theorem selfDualSupercuspidalComparison_reverse (n : ℕ)
    (h : SelfDualSupercuspidalComparison.{uF, uV} F n (ψ.scale (-1)) (negatedSelfDualHaar F ψ μ) m) :
    SelfDualSupercuspidalComparison.{uF, uV} F m ψ μ n := by
  intro V₁ V₂ _ _ _ _ π₁ π₂ h₁ h₂ hsc₁ hsc₂ ω₂ hω₂
  obtain ⟨ω₁, hω₁⟩ := UniformRankOneTwist.exists_hasGLCentralCharacter F π₁ h₁.2.1 h₁.1
  apply leviLocalCoefficientGammaComparison_of_reflection F π₁ π₂ ψ μ ω₁ ω₂ h₁ h₂ hω₁ hω₂ μ.val μ.val
  exact h _ _ (isGeneric_reflectedBlock F π₂ ψ h₂) (isGeneric_reflectedBlock F π₁ ψ h₁)
    (isSupercuspidal_reflectedBlock F π₂ hsc₂) (isSupercuspidal_reflectedBlock F π₁ hsc₁)
    _ (hasGLCentralCharacter_reflectedBlock F π₁ ω₁ hω₁)

/-- Both orderings of ranks one and two have the unscaled comparison. -/
theorem selfDualSupercuspidalComparison_one_two (hψ : (T).additiveConductor ψ = 0) :
    SelfDualSupercuspidalComparison.{uF, uV} F 0 ψ μ 1 ∧
      SelfDualSupercuspidalComparison.{uF, uV} F 1 ψ μ 0 := by
  have hψ' := (HighlyRamified.additiveConductor_scale_neg_one F ψ).trans hψ
  exact ⟨selfDualSupercuspidalComparison_adjacent F 0 ψ μ hψ
      (exactAdjacentNormalization_zero F ψ μ.val),
    selfDualSupercuspidalComparison_reverse F 1 ψ μ 0
      (selfDualSupercuspidalComparison_adjacent F 0 _ _ hψ'
        (exactAdjacentNormalization_zero F _ _))⟩

end Langlands.Shahidi
