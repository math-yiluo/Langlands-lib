import Langlands.Representation.Shahidi.RectangularExchangeCompactPivot

/-! # Compact support in the square target coordinate -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory RankinSelberg Whittaker

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance fieldSecondCountable : SecondCountableTopology F.Carrier := (T).secondCountableTopology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel F.Carrier
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩
private local instance glTopologicalGroup (k : ℕ) :
    IsTopologicalGroup (GeneralLinear k F.Carrier) := (T).generalLinearTopologicalGroup k

variable (m d : ℕ)

local notation "r" => (m + 1)
local notation "c" => (d + 1)
local notation "n" => (d + 1 + m)
local notation "bRank" => (d + 1 + (m + 1))
local notation "G" => GeneralLinear (m + 1) F.Carrier
local notation "Gt" => GeneralLinear ((m + 1) + (d + 1 + (m + 1))) F.Carrier
local notation "YMat" => Matrix (Fin (d + 1)) (Fin (m + 1)) F.Carrier
local notation "XMat" => Matrix (Fin (m + 1)) (Fin (d + 1)) F.Carrier
local notation "Mat" => Matrix (Fin (m + 1)) (Fin (m + 1)) F.Carrier
local notation "Front" => Matrix (Fin (d + 1 + (m + 1))) (Fin (m + 1)) F.Carrier
local notation "w" => blockWeyl r bRank F.Carrier
local notation "w₀" => blockWeyl c r F.Carrier
local notation "hr" => Nat.succ_pos m
local notation "hbRank" => Nat.succ_pos (d + 1 + m)

/-- The square target coordinate recovered from the pivot, the target
column block and the transformed source coordinate. -/
def rectangularExchangeTargetSquare (g : G) (X : XMat) (Z : Front) : Mat :=
  let Z' : Front := (w₀).val * Z
  let tail : Mat := Matrix.of fun i j => Z' (i.natAdd c) j
  let head : YMat := Matrix.of fun i j => Z' (i.castAdd r) j
  tail - (g⁻¹).val + X * head

theorem continuous_rectangularExchangeTargetSquare :
    Continuous (fun z : G × XMat × Front => rectangularExchangeTargetSquare F m d z.1 z.2.1 z.2.2) := by
  have hZ : Continuous (fun z : G × XMat × Front => (w₀).val * z.2.2) :=
    continuous_const.matrix_mul continuous_snd.snd
  have h₂ : Continuous (fun z : G × XMat × Front =>
      (Matrix.of fun i j => ((w₀).val * z.2.2) (i.natAdd c) j : Mat)) := by
    apply continuous_pi
    intro i
    exact (continuous_apply (i.natAdd c)).comp hZ
  have h₁ : Continuous (fun z : G × XMat × Front =>
      (Matrix.of fun i j => ((w₀).val * z.2.2) (i.castAdd r) j : YMat)) := by
    apply continuous_pi
    intro i
    exact (continuous_apply (i.castAdd r)).comp hZ
  have hInv : Continuous (fun z : G × XMat × Front => (z.1⁻¹).val) :=
    Units.continuous_val.comp continuous_fst.inv
  exact (h₂.sub hInv).add (continuous_snd.fst.matrix_mul h₁)

@[simp] theorem rectangularExchangeTargetSquare_affineEquiv (g : G) (X : XMat) (Y : YMat) (B : Mat) :
    rectangularExchangeTargetSquare F m d g X (rectangularExchangeAffineEquiv F m d g X (Y, B)) = B := by
  have hw : (w₀).val * (w₀⁻¹).val = 1 := (w₀).val_inv
  simp only [rectangularExchangeTargetSquare, rectangularExchangeAffineEquiv_apply,
    ← Matrix.mul_assoc (w₀).val, hw, Matrix.one_mul, rectangularExchangeLower]
  have h₂ : (Matrix.of fun i j => exchangeJoinRows (-(Y * (g⁻¹).val))
      (B + (g⁻¹).val + X * Y * (g⁻¹).val) (i.natAdd c) j) = B + (g⁻¹).val + X * Y * (g⁻¹).val := by
    ext i j
    exact exchangeJoinRows_right _ _ i j
  have h₁ : (Matrix.of fun i j => exchangeJoinRows (-(Y * (g⁻¹).val))
      (B + (g⁻¹).val + X * Y * (g⁻¹).val) (i.castAdd r) j) = -(Y * (g⁻¹).val) := by
    ext i j
    exact exchangeJoinRows_left _ _ i j
  rw [h₂, h₁]
  change B + (g⁻¹).val + X * Y * (g⁻¹).val - (g⁻¹).val + (X * (-(Y * (g⁻¹).val)) : Mat) = B
  rw [Matrix.mul_neg, ← Matrix.mul_assoc]
  abel

variable {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  (π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear (d + 1 + (m + 1)) F.Carrier) V₂)
  (v₁ : V₁) (v₂ : V₂)
  (ψ : UnitaryAdditiveCharacter F.Carrier) (ν : AdditiveHaarMeasure F.Carrier) (s : ℂ)
  (L₁ : SmoothDual π₁) (ℓ₂ : glFunctionals ψ (d + 1 + m) π₂)

local notation "E" => PadicField.TopologicalData.shahidiSourceEval T hr hbRank s π₁ π₂
local notation "ρ" => pairRepresentation hr hbRank π₁ π₂
local notation "V" => PiTensorProduct ℂ (pairCarrier V₁ V₂)
local notation "Λ" => pairFunctional L₁.val ℓ₂.val
local notation "μM" => rectangularMeasure ν r r
local notation "μF" => rectangularMeasure ν bRank r
local notation "η" => rectangularExchangePivotHaar F m ν

set_option maxHeartbeats 5900000 in
set_option maxRecDepth 3400 in
/-- For bounded target column blocks, testing the weak integral against the
compactly supported pivot coefficients gives a uniform compact support in
the square target variable. -/
theorem exists_rectangularExchange_square_support
    (hπ₁ : IsSmooth π₁) (hcusp : GeneralLinear.IsSupercuspidal π₁) (hirr : π₁.IsIrreducible)
    (hW : HasWhittakerCompactScalarCover F n (fun g => ℓ₂.val (π₂ g v₂)))
    (f : (T).ShahidiSourceSpace hr hbRank s π₁ π₂) (φ : SchwartzBruhat Front)
    (hf : IsRectangularExchangeSeed F m d π₁ π₂ s v₁ v₂ f φ)
    (ω₁ : F.Carrierˣ →* ℂˣ) (hω : Classification.HasScalarCharacter π₁ GeneralLinear.scalar ω₁)
    (A : Gt → V) (hA : HasIntertwiningIntegral r bRank ρ μF (E f) A)
    (L : SmoothDual ρ) (hL : L.val = Λ)
    (C : Set XMat) (hC : IsCompact C) :
    ∃ B₀ : Set Mat, IsCompact B₀ ∧ ∀ X ∈ C, ∀ B ∉ B₀,
      Λ (A (w⁻¹ * upper r bRank F.Carrier (exchangeJoinColumns X B))) = 0 := by
  obtain ⟨Q, hQ, hcov⟩ := exists_rectangularExchange_compactPivot F m d π₁ hπ₁ hcusp hirr
    L₁ v₁ _ hW C hC
  let B₀ := (fun z : G × XMat × Front => rectangularExchangeTargetSquare F m d z.1 z.2.1 z.2.2) ''
    (Q ×ˢ (C ×ˢ tsupport (φ : Front → ℂ)))
  refine ⟨B₀, (hQ.prod (hC.prod φ.hasCompactSupport)).image
    (continuous_rectangularExchangeTargetSquare F m d), ?_⟩
  intro X hX B hB
  let U := w⁻¹ * upper r bRank F.Carrier (exchangeJoinColumns X B)
  have he := (hA U L).2
  rw [hL] at he
  rw [← he]
  have hz (x : Front) : Λ (E f (w * intertwiningUnipotent r bRank F.Carrier x * U)) = 0 := by
    obtain ⟨⟨Y, H⟩, rfl⟩ := (exchangeJoinRowsEquiv (F := F.Carrier) («c» := c) (t := r) («r» := r)).surjective x
    rw [exchangeJoinRowsEquiv_apply]
    by_cases hH : H ∈ Set.range (Units.val : G → Mat)
    · obtain ⟨g, rfl⟩ := hH
      by_contra hn
      change Λ (E f (w * intertwiningUnipotent r bRank F.Carrier (exchangeJoinRows Y g.val) *
        (w⁻¹ * upper r bRank F.Carrier (exchangeJoinColumns X B)))) ≠ 0 at hn
      rw [rectangularExchange_scalarIntegrand_whittaker F m d π₁ π₂ s v₁ v₂ ψ L₁.val ℓ₂ f φ
        hf ω₁ hω] at hn
      obtain ⟨hCoeff, hCut⟩ := mul_ne_zero_iff.mp hn
      obtain ⟨hCoeff, h₂⟩ := mul_ne_zero_iff.mp hCoeff
      have hg := hcov X g hX (mul_ne_zero_iff.mp hCoeff).2 h₂
      let Z := rectangularExchangeAffineEquiv F m d g X (Y, B)
      have hZ : Z ∈ tsupport (φ : Front → ℂ) := subset_closure (by
        change φ Z ≠ 0
        simpa only [Z, rectangularExchangeAffineEquiv_apply] using (mul_ne_zero_iff.mp hCut).2)
      exact hB ⟨(g, X, Z), ⟨hg, hX, hZ⟩, rectangularExchangeTargetSquare_affineEquiv F m d g X Y B⟩
    · rw [rectangularExchange_eval_singular F m d π₁ π₂ s v₁ v₂ f φ hf Y H X B hH, map_zero]
  change ∫ x : Front, Λ (E f (w * intertwiningUnipotent r bRank F.Carrier x * U)) ∂μF = 0
  simp only [hz, integral_zero]

set_option maxHeartbeats 3100000 in
/-- Enlarging the square target truncation beyond its uniform compact
support gives the full fixed-column formula. -/
theorem exists_rectangularExchange_testedIntegral_on
    (hπ₁ : IsSmooth π₁) (hπ₂ : IsSmooth π₂)
    (hcusp : GeneralLinear.IsSupercuspidal π₁) (hirr : π₁.IsIrreducible)
    (hW : HasWhittakerCompactScalarCover F n (fun g => ℓ₂.val (π₂ g v₂)))
    (f : (T).ShahidiSourceSpace hr hbRank s π₁ π₂) (φ : SchwartzBruhat Front)
    (hf : IsRectangularExchangeSeed F m d π₁ π₂ s v₁ v₂ f φ)
    (ω₁ : F.Carrierˣ →* ℂˣ) (hω : Classification.HasScalarCharacter π₁ GeneralLinear.scalar ω₁)
    (A : Gt → V) (hA : HasIntertwiningIntegral r bRank ρ μF (E f) A)
    (L : SmoothDual ρ) (hL : L.val = Λ)
    (C : Set XMat) (hC : IsCompact C) :
    ∃ B₀ : Set Mat, IsCompact B₀ ∧ ∀ X ∈ C, ∀ B₁ : Set Mat, B₀ ⊆ B₁ →
      (∫ B in B₁, Λ (A (w⁻¹ * upper r bRank F.Carrier (exchangeJoinColumns X B))) ∂μM) =
        (ω₁ (-1) : ℂ) *
        (∫ g, rectangularExchangeMellinKernel F m d π₁ π₂ L₁.val ℓ₂.val v₁ v₂ s g X ∂η) *
        ∫ Z, rectangularExchangePhasedCutoff F m d ψ φ Z ∂μF := by
  obtain ⟨B₀, hB₀, hs⟩ := exists_rectangularExchange_square_support F m d π₁ π₂ v₁ v₂ ψ ν s L₁ ℓ₂
    hπ₁ hcusp hirr hW f φ hf ω₁ hω A hA L hL C hC
  refine ⟨B₀, hB₀, fun X hX B₁ hsub => ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun B hB => hs X hX B (fun hb => hB (hsub hb)))]
  exact (rectangularExchange_testedIntegral F m d π₁ π₂ L₁.val v₁ v₂ ψ ν s ℓ₂
    hπ₁ hπ₂ X f φ hf ω₁ hω A hA L hL
    (rectangularExchange_integrableMellinKernel F m d π₁ π₂ hπ₁ hπ₂ hcusp hirr
      L₁ ℓ₂.val v₁ v₂ hW ν s X)).2

end Langlands.Shahidi
