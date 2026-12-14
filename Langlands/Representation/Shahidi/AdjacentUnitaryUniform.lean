import Langlands.Representation.Shahidi.AdjacentStableComparison
import Langlands.Representation.Shahidi.ReflectedPairGamma
import Langlands.Representation.Shahidi.SupercuspidalWhittakerScalarCover
import Langlands.Representation.Shahidi.LeviLocalCoefficientExistenceProof
import Langlands.Representation.Shahidi.LeviLocalCoefficientPadic
import Langlands.Representation.NormalizedIntertwining.CocycleWhittakerPairing
import Langlands.Representation.RankinSelberg.UniformRankOneTwistProof

/-! # A common measure for the adjacent unitary supercuspidal comparison -/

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

/-- One scalar intertwining Haar measure for all generic unitarizable
supercuspidal pairs of adjacent ranks, smaller block first. -/
def LeviUniformUnitarySupercuspidalAdjacent : Prop :=
  ∃ μI : AdditiveHaarMeasure F.Carrier,
    ∀ {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
      (π₁ : Representation ℂ G₁ V₁) (π₂ : Representation ℂ G₂ V₂),
      IsGeneric ψ m π₁ → IsGeneric ψ (1 + m) π₂ → IsUnitarizable π₁ → IsUnitarizable π₂ →
      GeneralLinear.IsSupercuspidal π₁ → GeneralLinear.IsSupercuspidal π₂ →
      ∀ ω : F.Carrierˣ →* ℂˣ, Classification.HasGLCentralCharacter F.Carrier d₂ π₂ ω →
        IsLeviLocalCoefficientGammaComparison F ψ μ π₁ π₂ ω
          (rectangularMeasure μI d₂ r) (rectangularMeasure μ.val d₂ r) (rectangularMeasure μ.val r d₂)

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

private theorem exists_pos_nnreal_pow_eq (a : ℝ≥0) (ha : 0 < a) {m : ℕ} (hm : 0 < m) :
    ∃ b : ℝ≥0, 0 < b ∧ b ^ m = a := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  refine ⟨a ^ (m : ℝ)⁻¹, by positivity, ?_⟩
  rw [← NNReal.rpow_natCast, ← NNReal.rpow_mul, inv_mul_cancel₀ hm', NNReal.rpow_one]

set_option maxHeartbeats 11000000 in
set_option maxRecDepth 3800 in
/-- The uniform normalization is chosen first. Its positive scalar is
absorbed into the Haar measure of the intertwining rectangle. -/
theorem leviUniformUnitarySupercuspidalAdjacent (hψ : (T).additiveConductor ψ = 0) :
    LeviUniformUnitarySupercuspidalAdjacent.{uF, uV} F m ψ μ := by
  obtain ⟨ν, κ, hn⟩ := exists_adjacentNormalization.{uF, uV} F m ψ μ.val hψ
  have hk : 0 < κ := hn.2.2.2.1
  let a := κ.toNNReal
  have ha : 0 < a := Real.toNNReal_pos.mpr hk
  obtain ⟨b, hb, hbpow⟩ := exists_pos_nnreal_pow_eq a⁻¹ (inv_pos.mpr ha)
    (Nat.mul_pos (Nat.succ_pos (1 + m)) (Nat.succ_pos m))
  let μI := μ.val.scale b hb
  have hI : rectangularMeasure μI d₂ r = a⁻¹ • rectangularMeasure μ.val d₂ r := by
    rw [rectangularMeasure_eq_smul b (show μI.measure = b • μ.val.measure from rfl), hbpow]
  have hRow := (rowFourierCompatibility ψ μ.val r μ.property).2
  have hK (H : OpenSubgroup G₁) : ∃ J : OpenSubgroup G₁, IsCompact (J : Set G₁) ∧ J ≤ H := by
    obtain ⟨J, hJ, hJH⟩ := (T).generalLinearCompactOpen r (H : Set G₁) (H.isOpen.mem_nhds H.one_mem)
    exact ⟨J, hJ, hJH⟩
  refine ⟨μI, ?_⟩
  intro V₁ V₂ _ _ _ _ π₁ π₂ hπ₁ hπ₂ hunit₁ hunit₂ hsc₁ hsc₂ ω₂ hω₂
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
    hψ ν κ hn hRow hp₁ hπ₂.2.1.1 hsc₁ hπ₁.1 ω₁ hω₁ Γ hfe v₁ v₂ hv₁ hv₂ hW
    (LocalFactor.residueReflection F) (LocalFactor.coe_residueReflection F) C hC
  rw [show 1 + m + 1 = m + 1 + 1 by omega] at hprod
  have he := cancelSigns _ _ _ (pow_ne_zero _ (ω₁ (-1)).ne_zero) _ _ _ hstab hprod
  have hScaled := leviShahidiLocalCoefficient_smul_measure F π₁ π₂ hC
    (inv_ne_zero ha.ne') (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  refine ⟨(κ : ℂ) • C, G, ?_, hG, he⟩
  have ha' : (a : ℝ) = κ := Real.coe_toNNReal _ hk.le
  simpa only [hI, one_smul, NNReal.coe_inv, Complex.ofReal_inv, inv_inv, ha'] using hScaled

end Langlands.Shahidi
