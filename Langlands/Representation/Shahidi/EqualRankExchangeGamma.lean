import Langlands.Representation.Shahidi.EqualRankDualKirillov
import Langlands.Representation.Shahidi.EqualRankZetaContinuation

/-! # The equal-rank exchange Mellin identity with gamma -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear GodementJacquet.Padic HarmonicAnalysis MeasureTheory QuotientIntegration
open LocalFactor.PadicAbelian RankinSelberg Whittaker
open scoped NNReal ENNReal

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
local notation "G" => GeneralLinear (n + 1 + 1) F.Carrier
local notation "G₀" => GeneralLinear (n + 1) F.Carrier
local notation "N" => upperUnipotent (n + 1 + 1) F.Carrier
local notation "N₀" => upperUnipotent (n + 1) F.Carrier
local notation "Q" => LeftQuotient (GeneralLinear.upperUnipotent (n + 1 + 1) F.Carrier)
local notation "Q₀" => LeftQuotient (GeneralLinear.upperUnipotent (n + 1) F.Carrier)
local notation "K" => Conductor.principalLevelOpenSubgroup F.Carrier (n + 1)
local notation "K₀" => Conductor.principalLevelOpenSubgroup F.Carrier n
local notation "q" => PadicField.TopologicalData.residueCardinality T
local notation "z" => Subtype.val (matrixUniformizer F (n + 1))
local notation "abv" => normalizedAbsoluteValue T

/-- The sign in the exchange Mellin calculation before the open-cell
convolution contributes the first block's minus-one scalar. -/
def equalRankExchangeCentralSign (ω₁ ω₂ : F.Carrierˣ →* ℂˣ) : ℂ :=
  (ω₁ (-1) : ℂ) * (ω₂ (-1) : ℂ) ^ (r + 1)

private theorem scalar_neg_one : GeneralLinear.scalar (-1 : F.Carrierˣ) = (-1 : G) := by
  apply Units.ext
  ext i k
  change Matrix.diagonal (fun _ => (-1 : F.Carrier)) i k = (-(1 : Matrix _ _ F.Carrier)) i k
  by_cases h : i = k <;> simp [h]

private theorem minusOne_sq (ω : F.Carrierˣ →* ℂˣ) : (ω (-1) : ℂ) ^ 2 = 1 := by
  have h : (-1 : F.Carrierˣ) ^ 2 = 1 := by simp
  simpa only [map_pow, map_one, Units.val_pow_eq_pow_val, Units.val_one] using
    congrArg (fun u : F.Carrierˣ => (ω u : ℂ)) h

private theorem star_minusOne (ω : F.Carrierˣ →* ℂˣ) :
    starRingEnd ℂ (ω (-1) : ℂ) = (ω (-1) : ℂ) := by
  rcases sq_eq_one_iff.mp (minusOne_sq F ω) with h | h <;> rw [h] <;> simp

variable {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  (π₁ : Representation ℂ (GeneralLinear (n + 1 + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear (n + 1 + 1) F.Carrier) V₂)
  (ψ : UnitaryAdditiveCharacter F.Carrier)

private theorem whittaker_minusOne
    {V : Type uV} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V)
    (ℓ : glFunctionals ψ r π) {ω : F.Carrierˣ →* ℂˣ}
    (hω : Classification.HasScalarCharacter π GeneralLinear.scalar ω) (g : G) (v : V) :
    ℓ.val (π ((-1 : G) * g) v) = (ω (-1) : ℂ) * ℓ.val (π g v) := by
  rw [← scalar_neg_one F n, map_mul, Module.End.mul_apply, hω (-1), map_smul, smul_eq_mul]

variable (ν : AdditiveHaarMeasure F.Carrier)
local notation "η[" d "]" =>
  equalRankExchangeHaar F d (rectangularMeasure ν (d + 1) (d + 1))

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 3500 in
set_option linter.overlappingInstances false in
/-- The two JPSS test integrals give the exchange multiplier at every
regular parameter in the common central contraction domain. The test
levels can vary with the parameter. -/
theorem equalRankExchangeMellin_mul_gamma
    (hψ : (T).additiveConductor ψ = 0) (hν : IsRowSelfDual ψ ν (r + 1))
    (dn : Measure N) [dn.IsHaarMeasure] [dn.Regular] [dn.IsMulRightInvariant]
    (dn₀ : Measure N₀) [dn₀.IsHaarMeasure] [dn₀.Regular] [dn₀.IsMulRightInvariant]
    (μ : Measure Q) (μ₀ : Measure Q₀)
    (hμ : IsCompatible N η[n + 1] dn μ) (hμ₀ : IsCompatible N₀ η[n] dn₀ μ₀)
    (κ : ℝ) (hκ : HasUniformPrincipalOrbitMass F ν n μ μ₀ κ) (c : ℝ≥0)
    (ℓ₁ : glFunctionals ψ r π₁) (ℓ₂ : glFunctionals ψ r π₂)
    (hπ₁ : IsSmooth π₁) (hπ₂ : IsAdmissible π₂)
    (hsc : GeneralLinear.IsSupercuspidal π₂) (hirr : π₂.IsIrreducible)
    (hc : ∀ H : OpenSubgroup G, ∃ J : OpenSubgroup G, IsCompact (J : Set G) ∧ J ≤ H)
    (b : InvariantPositiveForm π₂) (hb : IsWhittakerPairingNormalized ψ r π₂ b ℓ₂ dn)
    {ω₁ ω₂ : F.Carrierˣ →* ℂˣ}
    (hω₁ : Classification.HasScalarCharacter π₁ GeneralLinear.scalar ω₁)
    (hω₂ : Classification.HasScalarCharacter π₂ GeneralLinear.scalar ω₂)
    (Γ : RatFunc ℂ)
    (hΓ : EqualRankGammaEquation q ψ abv μ ν π₁ (smoothContragredient π₂) ℓ₁
      (hermitianDualWhittakerFunctional F r π₂ ψ ℓ₂ b hπ₂ hc) Γ)
    (v₁ : V₁) (v₂ w : V₂) (h₂ : ℓ₂.val v₂ ≠ 0)
    (l : ℕ) (hl : ∀ k ∈ K₀ l, π₁ (kirillovInclusion r k) v₁ = v₁)
    (hw : HasPrincipalKirillovValues F n l ((((c • μ₀).real (equalRankKirillovOrbit F n l))⁻¹) : ℝ)
      (fun g => ℓ₂.val (π₂ (kirillovInclusion r g) w)))
    {j : ℕ} (hj : 0 < j) (hv₁ : ∀ k ∈ K j, π₁ k v₁ = v₁)
    (hw₂ : ∀ k ∈ K j, π₂ k w = w)
    (s : ℂ) (hs : ‖((ω₁ (uniformizerUnit T) : ℂ) * (ω₂ (uniformizerUnit T) : ℂ)⁻¹) *
      determinantWeight abv z s‖ < 1)
    (hreg : RationalEvaluation.RegularAt Γ (spectralPoint q s)) :
    let f := equalRankExchangeRowIntegrand F r π₁ π₂ s ℓ₁.val (b.rightFunctional w) v₁ v₂
      (equalRankRowPhaseCutoff F r ψ j)
    Integrable f η[n + 1] ∧
      RatFunc.eval (RingHom.id ℂ) (spectralPoint q s) Γ * (∫ g, f g ∂η[n + 1]) =
        ((κ / (c : ℝ) : ℝ) : ℂ) * equalRankExchangeCentralSign F n ω₁ ω₂ * (ℓ₁.val v₁ * ℓ₂.val v₂) := by
  let σ := smoothContragredient π₂
  let L₂ := hermitianDualWhittakerFunctional F r π₂ ψ ℓ₂ b hπ₂ hc
  let M₁ := modelMap π₁ ℓ₁ v₁
  let M₂ (v : V₂) := modelMap σ L₂ (b.toSmoothDual hπ₂.1 v)
  let Ψ := equalRankRowPhaseCutoff F r ψ j
  let O := equalRankKirillovOrbit F n l
  let m := (c • μ₀).real O
  let f := equalRankExchangeRowIntegrand F r π₁ π₂ s ℓ₁.val (b.rightFunctional w) v₁ v₂ Ψ
  let e₁ : ℂ := ω₁ (-1)
  let e₂ : ℂ := ω₂ (-1)
  let := (T).generalLinearSecondCountableTopology (r + 1)
  let := (T).generalLinearLocallyCompactSpace (r + 1)
  let : LocallyCompactSpace N := UpperUnipotent.locallyCompactSpace
  have hM₂ (v : V₂) (g : G) : (M₂ v).val.val g = starRingEnd ℂ (ℓ₂.val (π₂ g v)) := by
    change L₂.val (σ g (b.toSmoothDual hπ₂.1 v)) = _
    rw [← b.toSmoothDual_apply_action, hermitianDualWhittakerFunctional_apply]
  have hv (g : G) (v : V₂) :
      (M₂ v).val.val ((-1 : G) * g) = e₂ * starRingEnd ℂ (ℓ₂.val (π₂ g v)) := by
    rw [hM₂, whittaker_minusOne F n ψ π₂ ℓ₂ hω₂, map_mul, star_minusOne F]
  obtain ⟨ζ, hζ, -, hFE⟩ := hΓ
  have hsign : (ζ : ℂ) = e₂ := by
    have h := hζ (M₂ v₂) 1
    change (M₂ v₂).val.val ((-1 : G) * 1) = (ζ : ℂ) * (M₂ v₂).val.val 1 at h
    rw [hv, hM₂] at h
    simp only [map_one, Module.End.one_apply] at h
    exact (mul_right_cancel₀ ((map_ne_zero (starRingEnd ℂ)).mpr h₂) h).symm
  obtain ⟨Φ, R, Rdual, hΦ, hR, hRdual, he⟩ := hFE M₁ (M₂ w) Ψ
  obtain ⟨R₀, hR₀, hE⟩ := exists_equalRankZetaContinuation_of_exchange F r π₁ π₂ ν
    dn μ hμ ψ ℓ₁ ℓ₂ hπ₁ hπ₂ hsc hirr hc b hb hω₁ hω₂ v₁ v₂ w h₂ Ψ
  have hRR : R = R₀ := hR.unique (T).residueCardinality_gt_one hR₀
  subst R₀
  obtain ⟨hI, hRreg, hIval⟩ := hE s hs
  have hW (g : G) (k : K j) : M₁.val.val (g * k.val) = M₁.val.val g := by
    change ℓ₁.val (π₁ (g * k.val) v₁) = ℓ₁.val (π₁ g v₁)
    rw [map_mul, Module.End.mul_apply, hv₁ _ k.property]
  have hW' (g : G) (k : K j) : (M₂ w).val.val (g * k.val) = (M₂ w).val.val g := by
    rw [hM₂, hM₂, map_mul, Module.End.mul_apply, hw₂ _ k.property]
  have hcor₁ (k : G₀) (hk : k ∈ K₀ l) :
      M₁.val.val ((-1 : G) * kirillovInclusion r k) = e₁ * ℓ₁.val v₁ := by
    change ℓ₁.val (π₁ ((-1 : G) * kirillovInclusion r k) v₁) = _
    rw [whittaker_minusOne F n ψ π₁ ℓ₁ hω₁, hl k hk]
  have hcor₂ : HasPrincipalKirillovValues F n l (e₂ * ((m⁻¹ : ℝ) : ℂ))
      (fun g => (M₂ w).val.val ((-1 : G) * kirillovInclusion r g)) := by
    constructor
    · intro k hk
      change (M₂ w).val.val ((-1 : G) * kirillovInclusion r k) = _
      have h := hw.1 k hk
      change ℓ₂.val (π₂ (kirillovInclusion r k) w) = ((m⁻¹ : ℝ) : ℂ) at h
      rw [hv, h, Complex.conj_ofReal]
    · intro g hg
      change (M₂ w).val.val ((-1 : G) * kirillovInclusion r g) = 0
      have h := hw.2 g hg
      change ℓ₂.val (π₂ (kirillovInclusion r g) w) = 0 at h
      rw [hv, h, map_zero, mul_zero]
  let D : ℂ := (κ : ℂ) * ((μ₀.real O : ℂ) * ((e₁ * ℓ₁.val v₁) * (e₂ * ((m⁻¹ : ℝ) : ℂ))))
  have hdual (t : ℂ) :
      dualEqualRankModelIntegral ψ abv μ π₁ σ ℓ₁ L₂ M₁ (M₂ w) Φ t = D :=
    (equalRankDualIntegral_of_principalValues F n ψ M₁.val (M₂ w).val ν hψ hν
      dn dn₀ μ μ₀ hμ hμ₀ κ hκ hj hW hW' l _ _ hcor₁ hcor₂ Φ hΦ t).2
  have hD : HasRationalContinuation q
      (dualEqualRankModelIntegral ψ abv μ π₁ σ ℓ₁ L₂ M₁ (M₂ w) Φ) (RatFunc.C D) := by
    refine ⟨0, fun t _ => ⟨?_, ?_⟩⟩
    · rw [RatFunc.denom_C, Polynomial.eval_one]
      exact one_ne_zero
    · rw [hdual, RatFunc.eval_C, RingHom.id_apply]
  have hRd : Rdual = RatFunc.C D := hRdual.unique (T).residueCardinality_gt_one hD
  subst Rdual
  have hEval := he s hRreg (by simp) hreg
  rw [RatFunc.eval_C, RingHom.id_apply, hsign] at hEval
  have hpow : e₂ ^ r * e₂ ^ r = 1 := by
    rw [← mul_pow, ← pow_two, show e₂ ^ 2 = 1 from minusOne_sq F ω₂, one_pow]
  have hEval' : RatFunc.eval (RingHom.id ℂ) (spectralPoint q s) Γ *
      RatFunc.eval (RingHom.id ℂ) (spectralPoint q s) R = e₂ ^ r * D := by
    rw [hEval, ← mul_assoc, hpow, one_mul]
  have hm₀' := hμ₀.compactOpenQuotientOrbit_mass (K₀ l)
    (Conductor.isCompact_principalLevelOpenSubgroup F.Carrier n l)
  have hm₀ : 0 < μ₀.real O := ENNReal.toReal_pos hm₀'.1.ne' hm₀'.2.ne
  have hm : m = (c : ℝ) * μ₀.real O := by
    dsimp only [m]
    rw [measureReal_def, Measure.coe_nnreal_smul_apply, ENNReal.toReal_mul, ENNReal.coe_toReal]
    rfl
  have hm' : (μ₀.real O : ℂ) * ((m⁻¹ : ℝ) : ℂ) = ((c : ℝ) : ℂ)⁻¹ := by
    rw [hm, Complex.ofReal_inv, Complex.ofReal_mul, mul_inv_rev, ← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hm₀.ne'), one_mul]
  refine ⟨hI, ?_⟩
  change RatFunc.eval (RingHom.id ℂ) (spectralPoint q s) Γ * (∫ g, f g ∂η[n + 1]) = _
  change (∫ g, f g ∂η[n + 1]) = ℓ₂.val v₂ *
    RatFunc.eval (RingHom.id ℂ) (spectralPoint q s) R at hIval
  rw [hIval, mul_left_comm, hEval']
  unfold D equalRankExchangeCentralSign
  rw [show (μ₀.real O : ℂ) * ((e₁ * ℓ₁.val v₁) * (e₂ * ((m⁻¹ : ℝ) : ℂ))) =
    ((μ₀.real O : ℂ) * ((m⁻¹ : ℝ) : ℂ)) * (e₁ * ℓ₁.val v₁ * e₂) by ring, hm']
  rw [Complex.ofReal_div, pow_succ]
  change _ = (κ : ℂ) / ((c : ℝ) : ℂ) * (e₁ * (e₂ ^ r * e₂)) * (ℓ₁.val v₁ * ℓ₂.val v₂)
  rw [div_eq_mul_inv]
  ring

end Langlands.Shahidi
