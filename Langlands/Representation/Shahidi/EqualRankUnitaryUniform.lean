import Langlands.Representation.Shahidi.EqualRankStableComparison
import Langlands.Representation.Shahidi.EqualRankExchangeQuotient
import Langlands.Representation.Shahidi.UniformKirillovQuotient
import Langlands.Representation.Shahidi.LeviLocalCoefficientExistenceProof
import Langlands.Representation.Shahidi.LeviLocalCoefficientPadic
import Langlands.Representation.NormalizedIntertwining.CocycleWhittakerPairing
import Langlands.Representation.RankinSelberg.PadicGenericGammaFactor
import Langlands.Representation.RankinSelberg.HighlyRamified.Duality
import Langlands.Representation.RankinSelberg.SmoothDualPairFactors
import Langlands.Representation.RankinSelberg.UniformRankOneTwistProof
import Langlands.Representation.Whittaker.PadicCharacterIndependence

/-! # The uniform equal-rank comparison for a unitary supercuspidal block -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear GodementJacquet GodementJacquet.Padic HarmonicAnalysis
open LocalFactor.PadicAbelian MeasureTheory QuotientIntegration RankinSelberg Whittaker
open scoped NNReal _root_.Topology

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (n : ℕ)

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

local notation "r" => n + 1
local notation "d" => (n + 1 + 1)
local notation "G" => GeneralLinear (n + 1 + 1) F.Carrier
local notation "q" => PadicField.TopologicalData.residueCardinality T
local notation "abv" => normalizedAbsoluteValue T
local notation "z" => Subtype.val (matrixUniformizer F (n + 1))

/-- In equal ranks at least two, a uniform scalar intertwining Haar measure
works whenever the second block is unitary supercuspidal. -/
def LeviUniformUnitarySupercuspidalEqualRank
    (ψ : UnitaryAdditiveCharacter F.Carrier) (ν : SelfDualHaar T ψ) : Prop :=
  ∃ νI : AdditiveHaarMeasure F.Carrier,
    ∀ {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
      (π₁ : Representation ℂ G V₁) (π₂ : Representation ℂ G V₂),
      IsGeneric ψ r π₁ → IsGeneric ψ r π₂ → IsUnitarizable π₂ → GeneralLinear.IsSupercuspidal π₂ →
      ∀ ω : F.Carrierˣ →* ℂˣ, Classification.HasGLCentralCharacter F.Carrier d π₂ ω →
        IsLeviLocalCoefficientGammaComparison F ψ ν π₁ π₂ ω
          (rectangularMeasure νI d d) (rectangularMeasure ν.val d d) (rectangularMeasure ν.val d d)

private theorem isGeneric_smoothDual {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ψ : UnitaryAdditiveCharacter F.Carrier) (π : Representation ℂ G V)
    (hπ : IsGeneric ψ r π) : IsGeneric ψ r (smoothContragredient π) := by
  let e := inverseTransposeSmoothDualEquiv F π hπ.2.1 hπ.1
  have h := HighlyRamified.isGeneric_inverseTransposePullback F ψ π hπ
  exact (isGeneric_iff_of_equiv ψ r e).mp
    (((T).isGeneric_iff_character (inverseTransposePullback π) (ψ.scale (-1)) ψ).mp h)

private theorem exists_pos_nnreal_pow_eq (a : ℝ≥0) (ha : 0 < a) {m : ℕ} (hm : 0 < m) :
    ∃ b : ℝ≥0, 0 < b ∧ b ^ m = a := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  refine ⟨a ^ (m : ℝ)⁻¹, by positivity, ?_⟩
  rw [← NNReal.rpow_natCast, ← NNReal.rpow_mul, inv_mul_cancel₀ hm', NNReal.rpow_one]

set_option maxHeartbeats 13000000 in
set_option maxRecDepth 3800 in
/-- Choose the smaller quotient normalization and its last-row scalar
before the representations, then absorb their ratio in the rectangular
intertwining measure. -/
theorem leviUniformUnitarySupercuspidalEqualRank (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : SelfDualHaar T ψ) (hψ : (T).additiveConductor ψ = 0) :
    LeviUniformUnitarySupercuspidalEqualRank.{uF, uV} F n ψ ν := by
  let dn := equalRankExchangeUnipotentHaar F ν.val (n + 1)
  let dn₀ := equalRankExchangeUnipotentHaar F ν.val n
  let μ := unipotentQuotientHaar F.Carrier (n + 1)
  let μ₀ := unipotentQuotientHaar F.Carrier n
  have hμ := equalRankExchangeUnipotentHaar_compatible F ν.val (n + 1)
  have hμ₀ := equalRankExchangeUnipotentHaar_compatible F ν.val n
  obtain ⟨κ, hκ⟩ := exists_uniformPrincipalOrbitMass F ν.val n ψ dn dn₀ μ μ₀ hμ hμ₀
  let : μ₀.Regular := hμ₀.regular
  let : μ₀.IsOpenPosMeasure := hμ₀.isOpenPosMeasure
  obtain ⟨c, hc, hKir⟩ := exists_uniformKirillovPairingNormalization.{uF, uV} F r ψ dn μ₀
    hμ₀.right_invariant
  let a := (κ / (c : ℝ)).toNNReal
  have hap : 0 < κ / (c : ℝ) := div_pos hκ.1 (by exact_mod_cast hc)
  have ha : 0 < a := Real.toNNReal_pos.mpr hap
  obtain ⟨b, hb, hbpow⟩ := exists_pos_nnreal_pow_eq a⁻¹ (inv_pos.mpr ha)
    (Nat.mul_pos (Nat.succ_pos r) (Nat.succ_pos r))
  let νI := ν.val.scale b hb
  have hI : rectangularMeasure νI d d = a⁻¹ • rectangularMeasure ν.val d d := by
    rw [rectangularMeasure_eq_smul b (show νI.measure = b • ν.val.measure from rfl), hbpow]
  have hRow := (rowFourierCompatibility ψ ν.val d ν.property).2
  have hK (H : OpenSubgroup G) : ∃ J : OpenSubgroup G, IsCompact (J : Set G) ∧ J ≤ H := by
    obtain ⟨J, hJ, hJH⟩ :=
      (T).generalLinearCompactOpen d (H : Set G) (H.isOpen.mem_nhds H.one_mem)
    exact ⟨J, hJ, hJH⟩
  refine ⟨νI, ?_⟩
  intro V₁ V₂ _ _ _ _ π₁ π₂ hπ₁ hπ₂ hunit hsc ω₂ hω₂
  obtain ⟨ω₁, hω₁⟩ := UniformRankOneTwist.exists_hasGLCentralCharacter F π₁ hπ₁.2.1 hπ₁.1
  obtain ⟨ℓ₁, hℓ₁⟩ := hπ₁.2.2
  obtain ⟨ℓ₂, hℓ₂⟩ := hπ₂.2.2
  obtain ⟨b₀⟩ := hunit
  obtain ⟨k, hk, hpair⟩ := supercuspidalWhittakerPairingNormalization.{uF, uV} p F T r
    V₂ π₂ b₀ hπ₂.2.1.1 hsc hπ₂.1 ψ ℓ₂ hℓ₂ dn
  let b₁ := b₀.rescale k hk
  have hpair₀ := hKir V₂ π₂ b₁ ℓ₂ hπ₂.1 hsc hℓ₂ hpair
  let σ := smoothContragredient π₂
  let L₂ := hermitianDualWhittakerFunctional F r π₂ ψ ℓ₂ b₁ hπ₂.2.1 hK
  have hσ : IsGeneric ψ r σ := isGeneric_smoothDual F n ψ π₂ hπ₂
  let Γ : RatFunc ℂ := genericPairGammaFactor F le_rfl ψ ν.val ν.property π₁ σ hπ₁ hσ
  have hΓ := genericPairGammaFactor_isPadic F le_rfl ψ ν.val ν.property π₁ σ hπ₁ hσ
  have hgSym : IsPadicSymmetricGammaFactor F ψ ν.val π₁ σ Γ := by
    simpa only [IsPadicSymmetricGammaFactor, le_refl, ite_true] using hΓ
  have hEq : IsEqualRankGammaFactor q ψ abv ν.val π₁ σ Γ := by
    simpa only [IsPadicPairGammaFactor, IsPairGammaFactor, lt_irrefl, dite_false, dite_true] using hΓ
  have hex₁ : ∃ v, ℓ₁.val v ≠ 0 := by
    by_contra! h
    apply hℓ₁
    ext v
    exact h v
  have hex₂ : ∃ v, ℓ₂.val v ≠ 0 := by
    by_contra! h
    apply hℓ₂
    ext v
    exact h v
  obtain ⟨v₁, hv₁⟩ := hex₁
  obtain ⟨v₂, hv₂⟩ := hex₂
  have hL₂ : L₂.val ≠ 0 := by
    intro h
    have hv := hermitianDualWhittakerFunctional_apply F r π₂ ψ ℓ₂ b₁ hπ₂.2.1 hK v₂
    change L₂.val _ = _ at hv
    rw [h, LinearMap.zero_apply] at hv
    exact ((map_ne_zero (starRingEnd ℂ)).mpr hv₂) hv.symm
  let := unipotentHaar_isMulRightInvariant F.Carrier (n + 1)
  have hFE := hEq.2.2.2 μ (unipotentQuotientHaar_isCompatible F.Carrier (n + 1)) ℓ₁ L₂ hℓ₁ hL₂
  obtain ⟨C, hC⟩ := PadicField.TopologicalData.leviShahidiLocalCoefficientExistence.{uF, uV} T r r ψ hψ
    ν.val ν.val ν.val V₁ V₂ π₁ π₂ hπ₁ hπ₂
  obtain ⟨A, hA⟩ := hC.2 ℓ₁.val ℓ₁.property ℓ₂.val ℓ₂.property hℓ₁ hℓ₂
  let ω := (ω₁ (uniformizerUnit T) : ℂ) * (ω₂ (uniformizerUnit T) : ℂ)⁻¹
  obtain ⟨B, hB⟩ := exists_halfPlane_norm_matrixRatio_lt_one abv z
    (matrixUniformizer_det_abs_lt_one F r) ω 0
  let ε : ℂ := (ω₂ (-1) : ℂ) ^ d
  let S := ((fun t : ℝ => spectralPoint q (t : ℂ)) '' Set.Ioi (max A B)) \
    {x | Γ.denom.IsRoot x}
  have hS : S.Infinite := (infinite_spectralPoints_on_right (T).residueCardinality_gt_one _).sdiff
    (Polynomial.finite_setOfPred_isRoot (RatFunc.denom_ne_zero Γ))
  have haC : ((a : ℝ) : ℂ) = ((κ / (c : ℝ) : ℝ) : ℂ) := by
    congr 1
    exact Real.coe_toNNReal _ hap.le
  have heqC : (a : ℂ) • C = ε • Γ := by
    have hpoint (x : ℂ) (hx : x ∈ S) :
        RationalEvaluation.RegularAt (RatFunc.C (a : ℂ) * C) x ∧
        RationalEvaluation.RegularAt (RatFunc.C ε * Γ) x ∧
        RatFunc.eval (RingHom.id ℂ) x (RatFunc.C (a : ℂ) * C) =
          RatFunc.eval (RingHom.id ℂ) x (RatFunc.C ε * Γ) := by
      obtain ⟨t, ht, rfl⟩ := hx.1
      have hA' : A < (t : ℂ).re := by
        rw [Complex.ofReal_re]
        exact (le_max_left A B).trans_lt ht
      obtain ⟨hCreg, -, hAt⟩ := hA (t : ℂ) hA'
      have hΓreg : RationalEvaluation.RegularAt Γ (spectralPoint q (t : ℂ)) := hx.2
      have ht' : B < (t : ℂ).re := by
        rw [Complex.ofReal_re]
        exact (le_max_right A B).trans_lt ht
      have hAc : RationalEvaluation.RegularAt (RatFunc.C (a : ℂ)) (spectralPoint q (t : ℂ)) := by
        simp [RationalEvaluation.RegularAt]
      have hεc : RationalEvaluation.RegularAt (RatFunc.C ε) (spectralPoint q (t : ℂ)) := by
        simp [RationalEvaluation.RegularAt]
      refine ⟨hAc.mul hCreg, hεc.mul hΓreg, ?_⟩
      rw [RationalEvaluation.eval_mul hAc hCreg, RationalEvaluation.eval_mul hεc hΓreg,
        RatFunc.eval_C, RatFunc.eval_C, RingHom.id_apply, RingHom.id_apply, haC]
      exact equalRankStableCoefficient_mul_mass F n π₁ π₂ ν.val ψ (t : ℂ) hψ hRow dn dn₀
        μ μ₀ hμ hμ₀ κ hκ c hc ℓ₁ ℓ₂ hπ₁.2.1.1 hπ₂.2.1 hsc hπ₂.1 hK b₁ hpair hpair₀
        hω₁ hω₂ Γ hFE v₁ v₂ hv₁ hv₂ (by simpa only [add_zero] using hB _ ht') hΓreg _ hAt
    rw [RatFunc.smul_eq_C_mul, RatFunc.smul_eq_C_mul]
    exact rationalFunction_eq_of_infinite_eval_eq _ _ S hS
      (fun x hx => (hpoint x hx).1) (fun x hx => (hpoint x hx).2.1) (fun x hx => (hpoint x hx).2.2)
  have hScaled := leviShahidiLocalCoefficient_smul_measure F π₁ π₂ hC
    (inv_ne_zero ha.ne') (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  refine ⟨(a : ℂ) • C, Γ, ?_, hgSym, heqC⟩
  simpa only [hI, one_smul, NNReal.coe_inv, Complex.ofReal_inv, inv_inv] using hScaled

end Langlands.Shahidi
