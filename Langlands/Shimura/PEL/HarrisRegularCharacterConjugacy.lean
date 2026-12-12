import Langlands.Shimura.PEL.HarrisRegularCharacterLocalization
import Langlands.Shimura.PEL.HarrisKottwitzConjugationGeometry
import Langlands.Shimura.PEL.HarrisKottwitzCentralizerHaar
import Langlands.Shimura.PEL.HarrisKottwitzIntegratedAction
import Langlands.Analysis.OperatorTraceProof

/-! # Conjugation of the regular Harris character -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure Set
open Langlands.Analysis.OperatorIdeals
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.KottwitzReal

universe u v w a h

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

section Tests

omit [IsScalarTower E F A] in
private theorem conj_central_mul (x g : G) (z : Subgroup.center G) :
    x⁻¹ * (z.val * g) * x = z.val * (x⁻¹ * g * x) := by
  have hz : x⁻¹ * z.val = z.val * x⁻¹ := Subgroup.mem_center_iff.mp z.property _
  simp only [← mul_assoc, hz]

private def sectionConj (x : G₁) : G₁ ≃ₜ G₁ := by
  let : Module.Finite ℚ A := D.finite_rat
  exact (Homeomorph.mulLeft x⁻¹).trans (Homeomorph.mulRight x)

omit [IsScalarTower E F A] in
private theorem measurePreserving_sectionConj (μ : Measure G₁) [IsHaarMeasure μ]
    [IsMulRightInvariant μ] (x : G₁) :
    MeasurePreserving (sectionConj D x) μ μ := by
  let : Module.Finite ℚ A := D.finite_rat
  exact (measurePreserving_mul_right μ x).comp (measurePreserving_mul_left μ x⁻¹)

omit [IsScalarTower E F A] in
private theorem isSmoothReal_comp_conj {f : G → ℂ} (hf : (σ).IsSmoothReal f) (x : G) :
    (σ).IsSmoothReal (fun g => f (x⁻¹ * g * x)) := by
  intro d c g₀
  let e := (unitsConjAlgEquiv x.val.1).toLinearEquiv
  let c' := e.symm.trans c
  have hc (g : G) : c' (x⁻¹ * g * x).realElement = c g.realElement := by
    change c (e.symm (e g.realElement)) = c g.realElement
    rw [e.symm_apply_apply]
  obtain ⟨Ω, H, hΩ, h₀, hH, h⟩ := hf d c' (x⁻¹ * g₀ * x)
  rw [hc] at h₀
  refine ⟨Ω, H, hΩ, h₀, hH, fun g hg => ?_⟩
  have hg' : c' (x⁻¹ * g * x).realElement ∈ Ω := by rwa [hc]
  simpa only [hc] using h (x⁻¹ * g * x) hg'

omit [IsScalarTower E F A] in
private theorem hasCompactSupport_comp_conj {χ : Subgroup.center G →* ℂˣ} (x : G₁)
    (f : Langlands.Shimura.KottwitzReal.TestFunction σ χ) :
    HasCompactSupport (fun g : G₁ => f.toFun (x.val⁻¹ * g.val * x.val)) := by
  change HasCompactSupport ((fun g : G₁ => f.toFun g.val) ∘ sectionConj D x)
  exact f.compact.comp_homeomorph (sectionConj D x)

omit [IsScalarTower E F A] in
private theorem splitCovariance_comp_conj {χ : Subgroup.center G →* ℂˣ} (x : G)
    (f : Langlands.Shimura.KottwitzReal.TestFunction σ χ)
    (r : positiveRealScalars) (g : G) :
    f.toFun (x⁻¹ * (scalarPoint σ r.val * g) * x) =
      (χ (scalarCentral σ r.val) : ℂ) * f.toFun (x⁻¹ * g * x) := by
  have h := conj_central_mul D x g (scalarCentral σ r.val)
  change x⁻¹ * (scalarPoint σ r.val * g) * x =
    scalarPoint σ r.val * (x⁻¹ * g * x) at h
  rw [h]
  exact f.equivariant r _

/-- Conjugate a test function by a point of the norm-one group. -/
def conjugateTest {χ : Subgroup.center G →* ℂˣ} (x : G₁)
    (f : Langlands.Shimura.KottwitzReal.TestFunction σ χ) :
    Langlands.Shimura.KottwitzReal.TestFunction σ χ where
  toFun g := f.toFun (x.val⁻¹ * g * x.val)
  smooth := isSmoothReal_comp_conj D f.smooth x.val
  compact := hasCompactSupport_comp_conj D x f
  equivariant := splitCovariance_comp_conj D x.val f

omit [IsScalarTower E F A] in
private theorem conjugateTest_inv_apply {χ : Subgroup.center G →* ℂˣ} (x : G₁)
    (f : Langlands.Shimura.KottwitzReal.TestFunction σ χ) (g : G) :
    (conjugateTest D x (conjugateTest D x⁻¹ f)).toFun g = f.toFun g := by
  change f.toFun (x.val⁻¹⁻¹ * (x.val⁻¹ * g * x.val) * x.val⁻¹) = f.toFun g
  congr 1
  group

private theorem integrated_conjugateTest (P : RealRepresentation.{u,v,w,h} D C)
    (μ : Measure G₁) [IsHaarMeasure μ] {χ : Subgroup.center G →* ℂˣ} (x : G₁)
    (f : Langlands.Shimura.KottwitzReal.TestFunction σ χ) :
    P.integratedTestFunction μ (conjugateTest D x f) =
      ((P.action x.val).comp (P.integratedTestFunction μ f)).comp (P.action x.val⁻¹) := by
  let : Module.Finite ℚ A := D.finite_rat
  have : IsMulRightInvariant μ := isMulRightInvariant_normOne D C μ
  apply ContinuousLinearMap.ext
  intro v
  let F (g : G₁) := P.action x.val (f.toFun g.val • P.action g.val (P.action x.val⁻¹ v))
  calc
    P.integratedTestFunction μ (conjugateTest D x f) v =
        ∫ g : G₁, F (sectionConj D x g) ∂μ := by
      rw [RealRepresentation.integratedTestFunction_apply]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro g
      change f.toFun (x.val⁻¹ * g.val * x.val) • P.action g.val v =
        P.action x.val
          (f.toFun (x.val⁻¹ * g.val * x.val) • P.action (x.val⁻¹ * g.val * x.val) (P.action x.val⁻¹ v))
      rw [map_smul, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
      have h : x.val * (x.val⁻¹ * g.val * x.val) * x.val⁻¹ = g.val := by group
      rw [h]
    _ = ∫ g : G₁, F g ∂μ :=
      (measurePreserving_sectionConj D μ x).integral_comp (sectionConj D x).measurableEmbedding F
    _ = (((P.action x.val).comp (P.integratedTestFunction μ f)).comp (P.action x.val⁻¹)) v := by
      change (∫ g, F g ∂μ) = P.action x.val (P.integratedTestFunction μ f (P.action x.val⁻¹ v))
      rw [RealRepresentation.integratedTestFunction_apply]
      exact (P.action x.val).integral_comp_comm
        (integrable_testFunction_action D C P μ f (P.action x.val⁻¹ v))

private theorem hasTrace_conjugateTest (P : RealRepresentation.{u,v,w,h} D C)
    (μ : Measure G₁) [IsHaarMeasure μ] {χ : Subgroup.center G →* ℂˣ} (x : G₁)
    (f : Langlands.Shimura.KottwitzReal.TestFunction σ χ) {z : ℂ}
    (hz : P.HasTrace μ f.toFun z) :
    P.HasTrace μ (conjugateTest D x f).toFun z := by
  obtain ⟨hT, htrace⟩ := (hasTrace_iff_integratedTestFunction D C P μ f z).mp hz
  have h := operatorTraceCyclicity P.Space P.Space (P.integratedTestFunction μ f)
    (P.action x.val) (P.action x.val⁻¹) hT
  have hid : (P.action x.val⁻¹).comp (P.action x.val) = ContinuousLinearMap.id ℂ P.Space := by
    ext v
    change P.action x.val⁻¹ (P.action x.val v) = v
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  apply (hasTrace_iff_integratedTestFunction D C P μ (conjugateTest D x f) z).mpr
  rw [integrated_conjugateTest D C P μ]
  refine ⟨h.1, ?_⟩
  simpa only [hid, ContinuousLinearMap.comp_id, htrace] using h.2.2

end Tests

variable {D C} in
/-- The pullback of a regular character by conjugation on the norm-one
section is a regular character for the same representation. -/
theorem RealRepresentation.IsRegularCharacterFunction.conjugate
    {χ : Subgroup.center G →* ℂˣ} {P : RealRepresentation.{u,v,w,h} D C}
    {μ : Measure G₁} [IsHaarMeasure μ] {Θ : G → ℂ}
    (hΘ : P.IsRegularCharacterFunction μ χ Θ) (x : G₁) :
    P.IsRegularCharacterFunction μ χ (fun g => Θ (x.val⁻¹ * g * x.val)) := by
  let : Module.Finite ℚ A := D.finite_rat
  have : IsMulRightInvariant μ := isMulRightInvariant_normOne D C μ
  refine ⟨?_, ?_, fun f => ?_⟩
  · refine hΘ.1.comp ((continuous_const.mul continuous_id).mul continuous_const).continuousOn ?_
    intro g hg
    exact IsRegularSemisimple.of_isStablyConjugate D C hg
      (isStablyConjugate_of_isConj D (isConj_iff.mpr ⟨x.val⁻¹, by rw [inv_inv]⟩))
  · intro z g
    change Θ (x.val⁻¹ * (z.val * g) * x.val) = (χ⁻¹ z : ℂ) * Θ (x.val⁻¹ * g * x.val)
    rw [conj_central_mul D, hΘ.2.1]
  · let F (g : G₁) := (conjugateTest D x⁻¹ f).toFun g.val * Θ g.val
    have hF (g : G₁) : F (sectionConj D x g) = f.toFun g.val * Θ (x.val⁻¹ * g.val * x.val) :=
      congrArg (· * Θ (x.val⁻¹ * g.val * x.val)) (conjugateTest_inv_apply D x f g.val)
    have hp := measurePreserving_sectionConj D μ x
    have he := (sectionConj D x).measurableEmbedding
    have h := hΘ.2.2 (conjugateTest D x⁻¹ f)
    have hi : Integrable F μ := h.1
    refine ⟨((hp.integrable_comp_emb he).mpr hi).congr (Filter.Eventually.of_forall hF), ?_⟩
    have hint := hp.integral_comp he F
    simp_rw [hF] at hint
    rw [hint]
    have ht := hasTrace_conjugateTest D C P μ x (conjugateTest D x⁻¹ f) h.2
    have heq : (conjugateTest D x (conjugateTest D x⁻¹ f)).toFun = f.toFun :=
      funext (conjugateTest_inv_apply D x f)
    exact heq ▸ ht

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W] [FiniteDimensional L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- A regular trace character with the specified coefficient central character
is constant on full real conjugacy classes in the regular semisimple locus. -/
def HarrisRegularCharacterConjugacyStatement : Prop :=
  have := ‹FiniteDimensional L W›;
  ∀ (_hirr : IsIrreducibleCoefficient D ρ) {χ : Subgroup.center G →* ℂˣ}
    (_hχ : HasCentralCharacter σ (D.coefficientRepresentation ρ) χ)
    (μ : Measure G₁) [IsHaarMeasure μ] (P : RealRepresentation.{u,v,w,h} D C)
    {Θ : G → ℂ}, P.IsRegularCharacterFunction μ χ Θ →
      ∀ {g g' : G}, IsRegularSemisimple D C g → IsConj g g' → Θ g = Θ g'

theorem harrisRegularCharacterConjugacy :
    HarrisRegularCharacterConjugacyStatement.{u,v,w,a,h} D C ρ := by
  intro hirr χ hχ μ hμ P Θ hΘ g g' hg hconj
  obtain ⟨x, hx⟩ := exists_normOne_conjugator D hconj
  rw [hx]
  exact harrisRegularCharacterLocalization D C ρ hirr hχ μ P hΘ (hΘ.conjugate x) hg

end Langlands.Shimura.KottwitzReal
