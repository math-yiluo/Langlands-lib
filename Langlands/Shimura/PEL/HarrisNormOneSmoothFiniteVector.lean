import Langlands.Shimura.PEL.HarrisKottwitzCentralizerHaar
import Langlands.Shimura.PEL.HarrisNormOneConjugationBump
import Langlands.Shimura.PEL.HarrisNormOneSmoothedCoefficient

/-! # Smooth inverse coefficients from a unit finite vector -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure Set
open scoped ContDiff InnerProductSpace Matrix.Norms.Elementwise TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000

namespace Langlands.Shimura.KottwitzReal

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "K∞" => D.archimedeanCentralizer C
local notation "M" => ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)
local notation "p" => (fun g : G₁ => pointMatrices D C g.val)

private def smoothingIntegrand (P : RealRepresentation.{u,v,w,h} D C) (ψ : M → ℂ)
    (z : P.Space) (g : G₁) : P.Space :=
  ψ (p g) • P.action g.val z

private theorem integrable_smoothingIntegrand (μ : Measure G₁) [IsHaarMeasure μ]
    (P : RealRepresentation.{u,v,w,h} D C) (ψ : M → ℂ) (hψ : Continuous ψ)
    (hψc : HasCompactSupport (ψ ∘ p)) (z : P.Space) :
    Integrable (smoothingIntegrand D C P ψ z) μ := by
  let a (g : G₁) : P.Space := P.action g.val z
  have ha : Continuous a :=
    P.continuous_action.comp (continuous_subtype_val.prodMk continuous_const)
  have hp : Continuous p := (isClosedEmbedding_pointMatrices_normOne D C).continuous
  exact ((hψ.comp hp).smul ha).integrable_of_hasCompactSupport (hψc.smul_right (f' := a))

private def smoothingMap (μ : Measure G₁) [IsHaarMeasure μ]
    (P : RealRepresentation.{u,v,w,h} D C) (ψ : M → ℂ) (hψ : Continuous ψ)
    (hψc : HasCompactSupport (ψ ∘ p)) : P.Space →ₗ[ℂ] P.Space where
  toFun z := ∫ g, smoothingIntegrand D C P ψ z g ∂μ
  map_add' z w := by
    simp only [smoothingIntegrand, map_add, smul_add]
    exact integral_add (integrable_smoothingIntegrand D C μ P ψ hψ hψc z)
      (integrable_smoothingIntegrand D C μ P ψ hψ hψc w)
  map_smul' c z := by
    simp only [smoothingIntegrand, map_smul, RingHom.id_apply, smul_comm (ψ _) c]
    exact integral_smul c (smoothingIntegrand D C P ψ z)

private theorem smoothingMap_commutes (μ : Measure G₁) [IsHaarMeasure μ]
    (P : RealRepresentation.{u,v,w,h} D C) (ψ : M → ℂ) (hψ : Continuous ψ)
    (hψc : HasCompactSupport (ψ ∘ p)) (a : G₁)
    (hinv : ∀ g : G₁, ψ (p (a * g * a⁻¹)) = ψ (p g)) (z : P.Space) :
    smoothingMap D C μ P ψ hψ hψc (P.action a.val z) =
      P.action a.val (smoothingMap D C μ P ψ hψ hψc z) := by
  let : Module.Finite ℚ A := D.finite_rat
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  let : IsMulRightInvariant μ := isMulRightInvariant_normOne D C μ
  let L := P.action a.val
  let f := smoothingIntegrand D C P ψ
  change (∫ g, f (L z) g ∂μ) = L (∫ g, f z g ∂μ)
  rw [← L.integral_comp_comm (integrable_smoothingIntegrand D C μ P ψ hψ hψc z)]
  calc
    _ = ∫ g, f (L z) (a * g * a⁻¹) ∂μ :=
      ((integral_mul_left_eq_self (fun g => f (L z) (g * a⁻¹)) a).trans
        (integral_mul_right_eq_self (f (L z)) a⁻¹)).symm
    _ = _ := by
      apply integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
      have hprod : (a * g * a⁻¹).val * a.val = a.val * g.val := by
        change (a.val * g.val * a.val⁻¹) * a.val = a.val * g.val
        exact inv_mul_cancel_right _ _
      change ψ (p (a * g * a⁻¹)) • P.action (a * g * a⁻¹).val (P.action a.val z) =
        P.action a.val (ψ (p g) • P.action g.val z)
      rw [hinv, map_smul, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, hprod]

private theorem smoothingMap_ne_zero (μ : Measure G₁) [IsHaarMeasure μ]
    (P : RealRepresentation.{u,v,w,h} D C) (φ : M → ℝ)
    (hφ : Continuous φ) (hφc : HasCompactSupport (φ ∘ p)) (x : P.Space)
    (hφnonneg : ∀ m, 0 ≤ φ m) (hφ₁ : φ (p 1) = 1) (hx : x ≠ 0)
    (hφsupp : Function.support (φ ∘ p) ⊆ {g | 0 < (⟪x, P.action g.val x⟫_ℂ).re})
    (hc : HasCompactSupport ((Complex.ofReal ∘ φ) ∘ p)) :
    smoothingMap D C μ P (Complex.ofReal ∘ φ) (Complex.continuous_ofReal.comp hφ) hc x ≠ 0 := by
  let : Module.Finite ℚ A := D.finite_rat
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  let b (g : G₁) : ℝ := (⟪x, P.action g.val x⟫_ℂ).re
  have hb : Continuous b := Complex.continuous_re.comp (continuous_const.inner
    (P.continuous_action.comp (continuous_subtype_val.prodMk continuous_const)))
  have hb₁ : 0 < b 1 := by
    change 0 < (⟪x, P.action 1 x⟫_ℂ).re
    rw [map_one, one_apply_eq_self]
    change 0 < RCLike.re (⟪x, x⟫_ℂ)
    rw [inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr hx) _
  let L : P.Space →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ x).restrictScalars ℝ)
  have hpos : 0 < ∫ g : G₁, φ (p g) * b g ∂μ := by
    apply ((hφ.comp (isClosedEmbedding_pointMatrices_normOne D C).continuous).mul hb)
      |>.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (1 : G₁)) (hφc.mul_right (f' := b))
    · intro g
      by_cases hg : φ (p g) = 0
      · simp [hg]
      · exact mul_nonneg (hφnonneg _) (le_of_lt (hφsupp hg))
    · change φ (p 1) * b 1 ≠ 0
      simpa only [hφ₁, one_mul] using hb₁.ne'
  intro hzero
  have hL : L (smoothingMap D C μ P (Complex.ofReal ∘ φ)
      (Complex.continuous_ofReal.comp hφ) hc x) = ∫ g : G₁, φ (p g) * b g ∂μ := by
    refine (L.integral_comp_comm (integrable_smoothingIntegrand D C μ P _
      (Complex.continuous_ofReal.comp hφ) hc x)).symm.trans ?_
    apply integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    change (⟪x, (φ (p g) : ℂ) • P.action g.val x⟫_ℂ).re = _
    rw [inner_smul_right, Complex.re_ofReal_mul]
  rw [← hL, hzero, map_zero] at hpos
  exact (lt_irrefl 0) hpos

/-- A unitary representation on the norm-one group with a central character admits a unit
`K_∞`-finite vector whose inverse coefficients in the second variable are smooth on the slice. -/
def HarrisNormOneSmoothFiniteVectorStatement : Prop :=
  ∀ (μ : Measure G₁) [IsHaarMeasure μ],
  ∀ (P : RealRepresentation.{u,v,w,h} D C) (χ : Subgroup.center G →* ℂˣ),
    P.IsUnitaryOnNormOne → HasCentralCharacter σ P.linearAction χ →
    ∃ v : P.finitePart.toSubmodule, ‖(v : P.Space)‖ = 1 ∧
      ∀ y : P.Space, IsSmoothOnNormOne σ (fun g => ⟪y, P.action g.val⁻¹ (v : P.Space)⟫_ℂ)

theorem harrisNormOneSmoothFiniteVector : HarrisNormOneSmoothFiniteVectorStatement.{u,v,w,h} D C := by
  intro μ hμ P χ hP hχ
  let : IsHaarMeasure μ := hμ
  let : Nontrivial P.finitePart.toSubmodule := P.nontrivial_finitePart D C hP χ hχ
  obtain ⟨x, hx⟩ := exists_ne (0 : P.finitePart.toSubmodule)
  have hx' : (x : P.Space) ≠ 0 := fun h => hx (Subtype.ext h)
  let b (g : G₁) : ℝ := (⟪(x : P.Space), P.action g.val (x : P.Space)⟫_ℂ).re
  have haction (z : P.Space) : Continuous fun g : G₁ => P.action g.val z :=
    P.continuous_action.comp (continuous_subtype_val.prodMk continuous_const)
  have hb : Continuous b := Complex.continuous_re.comp (continuous_const.inner (haction x))
  have hb₁ : 0 < b 1 := by
    change 0 < (⟪(x : P.Space), P.action 1 (x : P.Space)⟫_ℂ).re
    rw [map_one, one_apply_eq_self]
    change 0 < RCLike.re (⟪(x : P.Space), (x : P.Space)⟫_ℂ)
    rw [inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr hx') _
  obtain ⟨φ, hφ, hφc, hφnonneg, hφ₁, hφsupp, hφconj⟩ :=
    harrisNormOneConjugationBump D C (b ⁻¹' Ioi 0) (isOpen_Ioi.preimage hb) hb₁
  let ψ : M → ℂ := Complex.ofReal ∘ φ
  have hψ : ContDiff ℝ ∞ ψ := Complex.ofRealCLM.contDiff.comp hφ
  have hp := isClosedEmbedding_pointMatrices_normOne D C
  have hφpc : HasCompactSupport (φ ∘ p) :=
    (hp.isProperMap.isCompact_preimage hφc).of_isClosed_subset (isClosed_tsupport _)
      (tsupport_comp_subset_preimage φ hp.continuous)
  have hψpc : HasCompactSupport (ψ ∘ p) :=
    hφpc.of_isClosed_subset (isClosed_tsupport _) (tsupport_comp_subset Complex.ofReal_zero (φ ∘ p))
  let T := smoothingMap D C μ P ψ hψ.continuous hψpc
  have hconj (k : K∞) (z : P.Space) :
      T (P.action (normalized σ k.val).val z) = P.action (normalized σ k.val).val (T z) :=
    smoothingMap_commutes D C μ P ψ hψ.continuous hψpc (normalized σ k.val)
      (fun g => congrArg Complex.ofReal (hφconj k g)) z
  let ρ : Representation ℂ K∞ P.Space := P.linearAction.comp (K∞).subtype
  let S : ρ.IntertwiningMap ρ := T.intertwiningMap_of_isIntertwiningMap ρ ρ fun k z => by
    let c := scalarCentral σ (scale σ k.val)
    let a := normalized σ k.val
    have hk : k.val = c.val * a.val := (scalarPoint_mul_normalized σ k.val).symm
    have hc (w : P.Space) : P.action c.val w = (χ c : ℂ) • w := hχ c w
    change T (P.action k.val z) = P.action k.val (T z)
    rw [hk, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hc, hc, map_smul, hconj k z]
  have hxfin : FiniteVectors.IsFiniteVector ρ (x : P.Space) := x.property
  let v : P.finitePart.toSubmodule := ⟨T x, FiniteVectors.IsFiniteVector.map S hxfin⟩
  have hv : (v : P.Space) ≠ 0 :=
    smoothingMap_ne_zero D C μ P φ hφ.continuous hφpc x hφnonneg hφ₁ hx' hφsupp hψpc
  let c : ℂ := (‖(v : P.Space)‖⁻¹ : ℝ)
  let e : P.finitePart.toSubmodule := c • v
  have he : ‖(e : P.Space)‖ = 1 := by
    change ‖c • (v : P.Space)‖ = 1
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
  have he' : (e : P.Space) = T (c • (x : P.Space)) := (map_smul T c (x : P.Space)).symm
  exact ⟨e, he, fun y => by
    rw [he']
    exact harrisNormOneSmoothedCoefficient D C μ P ψ hψ hψpc (c • (x : P.Space)) y⟩

end Langlands.Shimura.KottwitzReal
