import Langlands.Shimura.PEL.HarrisKottwitzRealTests
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # The bounded integrated action of a Harris test function -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure
open Langlands.Analysis.OperatorIdeals
open scoped TensorProduct Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.KottwitzReal

section Continuity

variable {A : Type*} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A] (σ : AlgebraInvolution ℚ A)

/-- Local smooth extensions in real coordinates give continuity in the inherited
real point topology. -/
theorem continuous_of_isSmoothReal {f : σ.Points ℝ → ℂ} (hf : σ.IsSmoothReal f) :
    Continuous f := by
  let B := ℝ ⊗[ℚ] A
  let : TopologicalSpace B := moduleTopology ℝ B
  let c := AlgebraInvolution.realLinearCoordinates A
  have hc : Continuous c := IsModuleTopology.continuous_of_linearMap c.toLinearMap
  have hval : Continuous fun g : σ.Points ℝ => g.realElement :=
    Units.continuous_val.comp (continuous_fst.comp continuous_subtype_val)
  have hcoord := hc.comp hval
  apply continuous_iff_continuousAt.mpr
  intro g
  obtain ⟨U, F, hU, hg, hF, hfF⟩ := hf _ c g
  have hF' : ContinuousAt F (c g.realElement) := hF.continuousOn.continuousAt (hU.mem_nhds hg)
  have h : ContinuousAt (fun k : σ.Points ℝ => F (c k.realElement)) g :=
    hF'.comp' (f := fun k : σ.Points ℝ => c k.realElement) hcoord.continuousAt
  refine h.congr ?_
  filter_upwards [hcoord.continuousAt.eventually_mem (hU.mem_nhds hg)] with k hk
  exact (hfF k hk).symm

end Continuity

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

variable (P : RealRepresentation.{u,v,w,h} D C)
variable (μ : Measure (normOne D.rationalInvolution)) [IsFiniteMeasureOnCompacts μ]
variable {χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ}
  (f : TestFunction D.rationalInvolution χ)

/-- The orbit of each Hilbert vector multiplied by a test function is Bochner
integrable on the norm-one group. -/
theorem integrable_testFunction_action (x : P.Space) :
    Integrable (fun g : G₁ => f.toFun (g : G) • P.action (g : G) x) μ := by
  let : Module.Finite ℚ A := D.finite_rat
  have hf := (continuous_of_isSmoothReal σ f.smooth).comp
    (continuous_subtype_val : Continuous (Subtype.val : G₁ → G))
  have hπ : Continuous fun g : G₁ => P.action g.val x :=
    P.continuous_action.comp (continuous_subtype_val.prodMk continuous_const)
  exact (hf.smul hπ).integrable_of_hasCompactSupport f.compact.smul_right

variable {D C} in
/-- The vectorwise integrals of a Harris test function define a bounded
operator on the actual Hilbert realization. -/
def RealRepresentation.integratedTestFunction : P.Space →L[ℂ] P.Space := by
  let T : P.Space →ₗ[ℂ] P.Space :=
    { toFun := fun x => ∫ g : G₁, f.toFun g.val • P.action g.val x ∂μ
      map_add' := fun x y => by
        simp only [map_add, smul_add]
        exact integral_add (integrable_testFunction_action D C P μ f x)
          (integrable_testFunction_action D C P μ f y)
      map_smul' := fun c x => by
        simp only [map_smul, RingHom.id_apply]
        simp_rw [smul_comm (f.toFun _) c, integral_smul] }
  apply T.mkContinuousOfExistsBound
  letI : Module.Finite ℚ A := D.finite_rat
  let s := tsupport (fun g : G₁ => f.toFun g.val)
  let actionOnSupport : s → P.Space →L[ℂ] P.Space := fun g => P.action g.val.val
  obtain ⟨b, hb⟩ := banach_steinhaus (g := actionOnSupport) (fun x => by
    have hπ : Continuous fun g : G₁ => P.action g.val x :=
      P.continuous_action.comp (continuous_subtype_val.prodMk continuous_const)
    obtain ⟨k, hk⟩ := f.compact.exists_bound_of_continuousOn hπ.continuousOn
    exact ⟨k, fun g => hk g.val g.property⟩)
  let b₀ : ℝ := max b 0
  have hb₀ (g : G₁) (hg : g ∈ s) : ‖P.action g.val‖ ≤ b₀ :=
    (hb ⟨g, hg⟩).trans (le_max_left _ _)
  have hf := (continuous_of_isSmoothReal σ f.smooth).comp
    (continuous_subtype_val : Continuous (Subtype.val : G₁ → G))
  have hnorm : Integrable (fun g : G₁ => ‖f.toFun g.val‖) μ :=
    hf.norm.integrable_of_hasCompactSupport (f.compact.comp_left norm_zero)
  refine ⟨(∫ g : G₁, ‖f.toFun g.val‖ ∂μ) * b₀, fun x => ?_⟩
  change ‖∫ g : G₁, f.toFun g.val • P.action g.val x ∂μ‖ ≤ _
  calc
    _ ≤ ∫ g : G₁, ‖f.toFun g.val‖ * (b₀ * ‖x‖) ∂μ := by
      apply norm_integral_le_of_norm_le (hnorm.mul_const _)
      filter_upwards with g
      rw [norm_smul]
      by_cases hg : f.toFun g.val = 0
      · simp [hg]
      · have hbnd := (P.action g.val).le_opNorm x
        exact mul_le_mul_of_nonneg_left (hbnd.trans (mul_le_mul_of_nonneg_right
          (hb₀ g (subset_tsupport _ hg)) (norm_nonneg x))) (norm_nonneg _)
    _ = _ := by rw [integral_mul_const, mul_assoc]

variable {D C} in
@[simp] theorem RealRepresentation.integratedTestFunction_apply (x : P.Space) :
    P.integratedTestFunction μ f x = ∫ g : G₁, f.toFun g.val • P.action g.val x ∂μ :=
  rfl

/-- The trace predicate on a test function tests its actual bounded integrated
operator for trace class and for the prescribed trace. -/
theorem hasTrace_iff_integratedTestFunction (z : ℂ) :
    P.HasTrace μ f.toFun z ↔
      IsTraceClass (P.integratedTestFunction μ f) ∧ operatorTrace (P.integratedTestFunction μ f) = z := by
  constructor
  · intro h
    obtain ⟨T, hT, hz, hx⟩ := h
    have he : T = P.integratedTestFunction μ f := ContinuousLinearMap.ext fun x => (hx x).2
    exact he ▸ ⟨hT, hz⟩
  · rintro ⟨hT, hz⟩
    exact ⟨P.integratedTestFunction μ f, hT, hz, fun x =>
      ⟨integrable_testFunction_action D C P μ f x, P.integratedTestFunction_apply μ f x⟩⟩

/-- The integrated-action integrand is constant along the positive split
centre when the representation has the inverse central character. -/
theorem testFunction_action_scalar_mul
    (hχ : HasCentralCharacter σ P.linearAction χ⁻¹) (r : positiveRealScalars) (g : G) (x : P.Space) :
    f.toFun (scalarPoint σ r.val * g) • P.action (scalarPoint σ r.val * g) x =
      f.toFun g • P.action g x := by
  let z := scalarCentral σ r.val
  let c : ℂ := (χ z : ℂ)
  let d : ℂ := (χ⁻¹ z : ℂ)
  have hz : P.action (scalarPoint σ r.val) (P.action g x) =
      d • P.action g x := by
    change P.linearAction z (P.action g x) = (χ⁻¹ z : ℂ) • P.action g x
    exact hχ z (P.action g x)
  have hcancel : c * d = 1 := by
    change (χ z).val * ((χ z)⁻¹).val = 1
    exact Units.mul_inv (χ z)
  rw [f.equivariant, map_mul]
  change (c * f.toFun g) • P.action (scalarPoint σ r.val) (P.action g x) = _
  rw [hz, smul_smul]
  rw [mul_comm c, mul_assoc, hcancel, mul_one]

end Langlands.Shimura.KottwitzReal
