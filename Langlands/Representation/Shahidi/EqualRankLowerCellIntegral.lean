import Langlands.Representation.Shahidi.EqualRankMellinKernel
import Langlands.Representation.Whittaker.TwoBlockCellSectionProof

/-! # The equal-rank weak intertwining integral on lower-cell sections -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory Whittaker

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (n : ℕ)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel F.Carrier
private local instance glMeasurable (n : ℕ) : MeasurableSpace (GeneralLinear n F.Carrier) := borel _

local notation "r" => (n + 1)
local notation "hr" => Nat.succ_pos n
local notation "D" => twoBlocks r r hr hr
local notation "G" => GeneralLinear r F.Carrier
local notation "G₂" => GeneralLinear (r + r) F.Carrier
local notation "Mat" => Matrix (Fin r) (Fin r) F.Carrier
local notation "w" => blockWeyl r r F.Carrier

variable {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  (π₁ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂) (s : ℂ)
  (v₁ : V₁) (v₂ : V₂)

local notation "E" => PadicField.TopologicalData.shahidiSourceEval T hr hr s π₁ π₂

/-- The translated open-cell section supported on the parabolic times
the opposite radical, with a prescribed pure-tensor restriction. -/
abbrev IsEqualRankLowerCellSeed (f : (T).ShahidiSourceSpace hr hr s π₁ π₂) (φ : Mat → ℂ) : Prop :=
  (∀ Y, E f (lower r r F.Carrier Y) = φ Y • pairTensor v₁ v₂) ∧
    ∀ x, E f x ≠ 0 → ∃ q : (D).parabolic F.Carrier, ∃ Y : Mat, x = q.val * lower r r F.Carrier Y

private theorem lower_mul_weyl (Y : Mat) :
    lower r r F.Carrier Y * w = w * intertwiningUnipotent r r F.Carrier Y := by
  simp only [lower, mul_assoc, inv_mul_cancel, mul_one]

set_option maxHeartbeats 2800000 in
/-- Any Schwartz–Bruhat cutoff times a pure tensor occurs on the lower cell. -/
theorem exists_equalRankLowerCellSeed (hπ₁ : IsSmooth π₁) (hπ₂ : IsSmooth π₂)
    (φ : SchwartzBruhat Mat) :
    ∃ f, IsEqualRankLowerCellSeed F n π₁ π₂ s v₁ v₂ f φ := by
  let π₁s := twist ((T).determinantComplexPower r (s / 2)) π₁
  let π₂s := twist ((T).determinantComplexPower r (-(s / 2))) π₂
  have h₁ : IsSmooth π₁s :=
    (isSmooth_twist_iff _ _ ((T).isOpen_ker_determinantComplexPower r (s / 2))).mpr hπ₁
  have h₂ : IsSmooth π₂s :=
    (isSmooth_twist_iff _ _ ((T).isOpen_ker_determinantComplexPower r (-(s / 2)))).mpr hπ₂
  obtain ⟨f₀, hcell, hres⟩ := twoBlockCellSection p F n n π₁s π₂s h₁ h₂ φ (pairTensor v₁ v₂)
  let f : (T).ShahidiSourceSpace hr hr s π₁ π₂ := (T).shahidiSource hr hr s π₁ π₂ w f₀
  have hEval (x : G₂) : E f x = twoBlockEval F n n π₁s π₂s f₀ (x * w) :=
    (T).shahidiSource_apply hr hr s π₁ π₂ w f₀ x
  refine ⟨f, ?_, ?_⟩
  · intro Y
    rw [hEval, lower_mul_weyl]
    exact hres Y
  · intro x hx
    have hmem : x * w ∈ twoBlockCell F n n := hcell.1 (fun hz => hx ((hEval x).trans hz))
    obtain ⟨q, Y, he⟩ := hmem
    refine ⟨q, Y, mul_right_cancel (b := w) ?_⟩
    simp only [he, mul_assoc, lower_mul_weyl]

variable (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (ℓ₂ : V₂ →ₗ[ℂ] ℂ)

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 3000 in
/-- A weak intertwining integral tested by the scalar functional is the
translated Mellin kernel integral for a lower-cell section. -/
theorem equalRank_lowerCell_scalarIntegral
    (μ : Measure Mat) [μ.IsAddHaarMeasure] (f : (T).ShahidiSourceSpace hr hr s π₁ π₂)
    (φ : Mat → ℂ) (hf : IsEqualRankLowerCellSeed F n π₁ π₂ s v₁ v₂ f φ)
    (ω₁ : F.Carrierˣ →* ℂˣ)
    (hω : Classification.HasScalarCharacter π₁ GeneralLinear.scalar ω₁)
    (A : G₂ → PiTensorProduct ℂ (pairCarrier V₁ V₂))
    (hA : HasIntertwiningIntegral r r (pairRepresentation hr hr π₁ π₂) μ (E f) A)
    (L : SmoothDual (pairRepresentation hr hr π₁ π₂))
    (hL : L.val = pairFunctional ℓ₁ ℓ₂) (Y : Mat) :
    let k (g : G) := equalRankExchangeMellinKernel F n π₁ π₂ s ℓ₁ ℓ₂ v₁ v₂ g * φ (Y + g.val)
    Integrable k (equalRankExchangeHaar F n μ) ∧
      pairFunctional ℓ₁ ℓ₂ (A (lower r r F.Carrier Y)) =
        (ω₁ (-1) : ℂ) * ∫ g : G, k g ∂equalRankExchangeHaar F n μ := by
  dsimp only
  let k (g : G) := equalRankExchangeMellinKernel F n π₁ π₂ s ℓ₁ ℓ₂ v₁ v₂ g * φ (Y + g.val)
  let t (X : Mat) := pairFunctional ℓ₁ ℓ₂ (E f
    (w * intertwiningUnipotent r r F.Carrier X * lower r r F.Carrier Y))
  have ht (X : Mat) (hX : X ∉ Set.range (Units.val : G → Mat)) : t X = 0 := by
    have hzero : E f (w * intertwiningUnipotent r r F.Carrier X * lower r r F.Carrier Y) = 0 := by
      by_contra hn
      obtain ⟨q, Z, he⟩ := hf.2 _ hn
      rw [intertwiningUnipotent_equalRanks] at he
      exact hX (exists_gl_of_equalRankExchange_mul_lower hr q he)
    simp only [t, hzero, map_zero]
  have he : (fun g : G => equalRankDeterminantDensity F n g⁻¹ • t (g⁻¹).val) =
      fun g => (ω₁ (-1) : ℂ) * k g := by
    funext g
    simpa only [k, t, mul_assoc] using
      equalRank_exchangeScalarIntegrand_inverted F n π₁ π₂ s ℓ₁ ℓ₂ v₁ v₂ f φ hf.1 ω₁ hω g Y
  have htest : Integrable t μ ∧ ∫ X, t X ∂μ = pairFunctional ℓ₁ ℓ₂ (A (lower r r F.Carrier Y)) := by
    simpa only [intertwiningIntegrand_apply, hL, t] using hA (lower r r F.Carrier Y) L
  obtain ⟨hI, hE⟩ := equalRank_integral_invertedCoordinate F n μ t ht
  change (Integrable t μ ↔ Integrable (fun g : G => equalRankDeterminantDensity F n g⁻¹ •
    t (g⁻¹).val) (equalRankExchangeHaar F n μ)) at hI
  change (∫ X, t X ∂μ) = ∫ g : G, equalRankDeterminantDensity F n g⁻¹ •
    t (g⁻¹).val ∂equalRankExchangeHaar F n μ at hE
  rw [he] at hI hE
  refine ⟨(integrable_const_mul_iff (Units.isUnit (ω₁ (-1))) k).1 (hI.1 htest.1), ?_⟩
  rw [← htest.2, hE, integral_const_mul]

end Langlands.Shahidi
