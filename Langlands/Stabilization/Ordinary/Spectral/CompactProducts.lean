import Langlands.Stabilization.Ordinary.Spectral.UnitaryOrbit
import Langlands.Analysis.SphericalIntegratedAction
import Langlands.TraceFormula.Ordinary.CompactCentralLift

/-! Products of integrated compact tests with fixed outer factors. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open MeasureTheory Langlands.TraceFormula.Ordinary Langlands.Analysis
open scoped CompactlySupported ComplexConjugate InnerProductSpace

namespace Langlands.Stabilization.Ordinary.Spectral.UnitaryOrbit

universe u v
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def involution (f : C_c(G, ℂ)) : C_c(G, ℂ) where
  toFun g := conj (f g⁻¹)
  continuous_toFun := (f.continuous.comp continuous_inv).star
  hasCompactSupport' := (f.hasCompactSupport.comp_isClosedEmbedding
    (Homeomorph.inv G).isClosedEmbedding).comp_left (map_zero (starRingEnd ℂ))

variable [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (dg : Measure G) [IsFiniteMeasureOnCompacts dg] (π : UnitaryClass.{u,v} G)

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
private theorem act_norm (g : G) (x : π.model.P.space) : ‖action π.model g x‖ = ‖x‖ :=
  π.model.isometry g x.val

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
private theorem act_cont (x : π.model.P.space) : Continuous (fun g => action π.model g x) :=
  continuous_induced_rng.mpr (π.model.continuous x.val)

omit [IsTopologicalGroup G] in
private theorem integrated_eq (f : C_c(G, ℂ)) :
    π.integratedLinear dg f = compactlySupportedIntegratedAction dg (action π.model)
      (act_norm π) (act_cont π) f := by
  apply ContinuousLinearMap.ext
  intro x
  exact π.model.integrated_apply dg f x

theorem integrated_involution [dg.IsInvInvariant] (f : C_c(G, ℂ)) :
    π.integratedLinear dg (involution f) = (π.integratedLinear dg f).adjoint := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm (π.integratedLinear dg f x) y,
    integrated_eq, integrated_eq, inner_compactlySupportedIntegratedAction,
    inner_compactlySupportedIntegratedAction, ← integral_conj]
  rw [← integral_inv_eq_self (fun g =>
    involution f g * ⟪x, action π.model g y⟫_ℂ) dg]
  apply integral_congr_ae
  refine ae_of_all _ fun g => ?_
  change conj (f (g⁻¹)⁻¹) * ⟪x, action π.model g⁻¹ y⟫_ℂ =
    conj (f g * ⟪y, action π.model g x⟫_ℂ)
  rw [inv_inv, map_mul, inner_conj_symm, ← unitary π.model g x (action π.model g⁻¹ y)]
  have h : action π.model g (action π.model g⁻¹ y) = y := by
    change (action π.model g * action π.model g⁻¹) y = _
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [h]

variable [LocallyCompactSpace G] [SigmaFinite dg] [dg.IsMulLeftInvariant]

theorem integrated_product (f h : C_c(G, ℂ)) :
    π.integratedLinear dg (compactlySupportedMulConvolution dg f h) =
      π.integratedLinear dg f * π.integratedLinear dg h := by
  simp only [integrated_eq]
  exact compactlySupportedIntegratedAction_convolution dg _ _ _ f h

omit [IsTopologicalGroup G] in
/-- The positive operator $A A^*$ attached to a compact test. -/
def positive (k : C_c(G, ℂ)) :=
  π.integratedLinear dg k * (π.integratedLinear dg k).adjoint

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [SigmaFinite dg] [dg.IsMulLeftInvariant] in
theorem positive_adjoint (k : C_c(G, ℂ)) :
    (positive dg π k).adjoint = positive dg π k := by
  unfold positive
  rw [← ContinuousLinearMap.star_eq_adjoint, star_mul, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_adjoint]

omit [IsTopologicalGroup G] in
/-- An integrated operator between two copies of the same positive operator. -/
def corner (k : C_c(G, ℂ)) :
    C_c(G, ℂ) →ₗ[ℂ] (π.model.P.space →L[ℂ] π.model.P.space) where
  toFun f := positive dg π k * π.integratedLinear dg f * positive dg π k
  map_add' f h := by rw [map_add, mul_add, add_mul]
  map_smul' c f := by
    rw [map_smul, RingHom.id_apply]
    apply ContinuousLinearMap.ext
    intro x
    simp

variable [dg.IsInvInvariant]

omit [LocallyCompactSpace G] [SigmaFinite dg] [dg.IsMulLeftInvariant] in
theorem corner_adjoint (k f : C_c(G, ℂ)) :
    corner dg π k (involution f) = (corner dg π k f).adjoint := by
  change positive dg π k * π.integratedLinear dg (involution f) * positive dg π k =
    (positive dg π k * π.integratedLinear dg f * positive dg π k).adjoint
  rw [integrated_involution, ← ContinuousLinearMap.star_eq_adjoint
    (positive dg π k * π.integratedLinear dg f * positive dg π k), star_mul, star_mul]
  simp only [ContinuousLinearMap.star_eq_adjoint, positive_adjoint, mul_assoc]

theorem corner_product (k f h : C_c(G, ℂ)) :
    ∃ b : C_c(G, ℂ), ∀ σ : UnitaryClass.{u,v} G,
      corner dg σ k b = (corner dg σ k f).comp (corner dg σ k h) := by
  let p := compactlySupportedMulConvolution dg k (involution k)
  refine ⟨compactlySupportedMulConvolution dg (compactlySupportedMulConvolution dg f p)
    (compactlySupportedMulConvolution dg p h), fun σ => ?_⟩
  have hp : σ.integratedLinear dg p = positive dg σ k :=
    (integrated_product dg σ k (involution k)).trans
      (congrArg (σ.integratedLinear dg k * ·) (integrated_involution dg σ k))
  change _ = corner dg σ k f * corner dg σ k h
  simp only [corner, LinearMap.coe_mk, AddHom.coe_mk, integrated_product, hp, mul_assoc]

theorem corner_factors (k f : C_c(G, ℂ)) :
    ∃ b : C_c(G, ℂ), ∀ σ : UnitaryClass.{u,v} G,
      corner dg σ k f = σ.integratedLinear dg k * σ.integratedLinear dg b *
        (σ.integratedLinear dg k).adjoint := by
  refine ⟨compactlySupportedMulConvolution dg (involution k)
    (compactlySupportedMulConvolution dg f k), fun σ => ?_⟩
  simp only [corner, LinearMap.coe_mk, AddHom.coe_mk, positive, integrated_product,
    integrated_involution, mul_assoc]

end Langlands.Stabilization.Ordinary.Spectral.UnitaryOrbit
