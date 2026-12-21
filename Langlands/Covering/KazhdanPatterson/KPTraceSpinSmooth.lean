import Langlands.Covering.KazhdanPatterson.KPTraceSpinTrace
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Smooth spin traces for smooth families of rotations -/

noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open CliffordAlgebra Filter
open Langlands.QuadraticForm (cliffordOrthogonalBasis cliffordOrthogonalBasis_apply)
open Langlands.QuadraticForm.CliffordSpinLift
open scoped ContDiff Topology
private local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)

variable {m : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "Q" => (realSpinForm m)
local notation "A" => (CliffordAlgebra Q)
local notation "Spin" => (RealCliffordSpin m)
local notation "B" => (Pi.basisFun ℝ (Fin m))
local notation "E" => (cliffordOrthogonalBasis Q B)
local notation "e" => (fun i => ι Q (B i))
local notation "τ" => (realSpinTrace m)
local notation "πₛ" => (realCliffordSpinProjection m)
local notation "u" => (fun r : Spin => (unit Q r : A))

private theorem actBasis (s : Spin) (i : Fin m) :
    ι Q (vectorAction Q s (B i)) = ∑ j, (πₛ s).val j i • e j := by
  conv_lhs => rw [← (B).sum_repr (vectorAction Q s (B i)), map_sum]
  simp only [map_smul, Pi.basisFun_repr, realCliffordSpinProjection_val,
    LinearMap.toMatrix'_apply, Pi.basisFun_apply, LinearEquiv.coe_coe]

variable {s : X → RealCliffordSpin m} {x : X}

/-- Smooth matrix entries for the rotation associated with a family of spin elements. -/
def SmoothRotationAt (s : X → Spin) (x : X) : Prop :=
  ∀ i j, ContDiffAt ℝ ∞ (fun t => (πₛ (s t)).val i j) x

private theorem SmoothRotationAt.word (h : SmoothRotationAt s x)
    (l : List (Fin m)) (L : A →ₗ[ℝ] ℝ) :
    ContDiffAt ℝ ∞ (fun t => L (u (s t) * (l.map e).prod * u (s t)⁻¹)) x := by
  induction l generalizing L with
  | nil =>
    simp only [List.map_nil,List.prod_nil,mul_one,map_inv,Units.mul_inv]
    exact contDiffAt_const
  | cons i l ih =>
    have he (t : X) : L (u (s t) * ((i :: l).map e).prod * u (s t)⁻¹) =
        ∑ j, (πₛ (s t)).val j i * (L.comp (LinearMap.mulLeft ℝ (e j)))
          (u (s t) * (l.map e).prod * u (s t)⁻¹) := by
      rw [List.map_cons, List.prod_cons, ← mul_assoc, unit_mul_vector, actBasis,
        Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, map_sum]
      simp only [smul_mul_assoc, map_smul, smul_eq_mul, LinearMap.comp_apply,
        LinearMap.mulLeft_apply, mul_assoc]
    simp_rw [he]
    exact ContDiffAt.sum fun j _ => (h j i).mul (ih _)

/-- Products with a translated inverse trace are smooth by averaging Clifford conjugations. -/
theorem SmoothRotationAt.trace_mul (h : SmoothRotationAt s x) (a b : Spin) :
    ContDiffAt ℝ ∞ (fun t => τ (a * s t) * τ ((s t)⁻¹ * b)) x := by
  have he (t : X) : τ (a * s t) * τ ((s t)⁻¹ * b) =
      (∑ S, (E).coord S (u a * (u (s t) * E S * u (s t)⁻¹) * u b)) / (2 : ℝ)^m := by
    apply (eq_div_iff (by positivity : (2 : ℝ)^m ≠ 0)).mpr
    simp only [realSpinTrace]
    rw [mul_comm _ ((2 : ℝ)^m), ← mul_assoc,
      ← sum_realClifford_bimult_coord m _ _ (involute_unit Q _)]
    simp only [map_mul, Units.val_mul, mul_assoc, Module.Basis.coord_apply]
  simp_rw [he]
  refine ContDiffAt.fun_div (ContDiffAt.sum fun S _ => ?_) contDiffAt_const (by positivity)
  rw [cliffordOrthogonalBasis_apply Q B (realSpinForm_basis_orthogonal m)]
  exact h.word _ (((E).coord S).comp ((LinearMap.mulRight ℝ (u b)).comp (LinearMap.mulLeft ℝ (u a))))

/-- Smoothness of the trace even when the trace itself vanishes at the base point. -/
theorem SmoothRotationAt.trace (h : SmoothRotationAt s x) (hc : ContinuousAt s x) :
    ContDiffAt ℝ ∞ (fun t => τ (s t)) x := by
  let f := fun t => τ ((s t)⁻¹ * s x)
  have hc' : ContinuousAt f x := (continuous_realSpinTrace m).continuousAt.comp
    (hc.inv.mul continuousAt_const)
  have hx : f x = 1 := by simp [f]
  have hp : ∀ᶠ t in 𝓝 x, 0 < f t := hc'.eventually (lt_mem_nhds (by rw [hx]; norm_num))
  have hs : ContDiffAt ℝ ∞ (fun t => f t ^ 2) x := by
    have ht := h.trace_mul (s x)⁻¹ (s x)
    simp_rw [show ∀ t, τ ((s x)⁻¹ * s t) = f t from fun t => by
      rw [← realSpinTrace_inv, mul_inv_rev, inv_inv]] at ht
    simpa only [sq, f] using ht
  have hf : ContDiffAt ℝ ∞ f x := by
    apply (hs.sqrt (by rw [hx]; norm_num)).congr_of_eventuallyEq
    filter_upwards [hp] with t ht using (Real.sqrt_sq ht.le).symm
  have ht := h.trace_mul 1 (s x)
  simp only [one_mul] at ht
  apply (ht.fun_div hf (by rw [hx]; norm_num)).congr_of_eventuallyEq
  filter_upwards [hp] with t ht using (mul_div_cancel_right₀ _ ht.ne').symm

end Langlands.KazhdanPatterson
