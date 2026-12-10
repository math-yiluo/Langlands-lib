import Batteries.Tactic.OpenPrivate
import Langlands.Representation.RealReductive.PositiveCartanChamber
import Mathlib.Topology.MetricSpace.ProperSpace

/-! # Cartan length on the split and compact factors -/

noncomputable section

open Metric

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.LinearLieGroup

open private adjoint_mem_pSpace from Langlands.Representation.RealReductive.PositiveCartanChamber
open private cartanHomeomorph from Langlands.Representation.RealReductive.SphericalFunction

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

private theorem cartanLength_trace_eq_half_form (x : A) :
    LinearMap.trace ℝ A (Algebra.lmul ℝ A (R.dagger x * x)) =
      involutionTraceForm R.dagger x x / 2 := by
  change regularTrace A (R.dagger x * x) = _
  rw [involutionTraceForm_apply]
  ring

theorem continuous_cartanLength_of_traceForm : Continuous R.cartanLength := by
  let := moduleNormedRing A
  let := moduleNormedAlgebra A
  let X (g : G) : A := (((cartanHomeomorph R).symm g).2 : R.lieAlgebra)
  have hX : Continuous X := continuous_subtype_val.comp (continuous_subtype_val.comp
    (continuous_snd.comp (cartanHomeomorph R).symm.continuous))
  have hform : Continuous (fun g : G => involutionTraceForm R.dagger (X g) (X g)) :=
    (involutionTraceForm R.dagger).toContinuousBilinearMap.continuous₂.comp (hX.prodMk hX)
  change Continuous (fun g => Real.sqrt
    (LinearMap.trace ℝ A (Algebra.lmul ℝ A (R.dagger (X g) * X g))))
  simp_rw [R.cartanLength_trace_eq_half_form]
  exact Real.continuous_sqrt.comp (hform.div_const 2)

private theorem traceForm_adjoint_compact (k : R.maximalCompact) (X : R.lieAlgebra) :
    involutionTraceForm R.dagger (R.adjoint (k : G) X : R.lieAlgebra)
      (R.adjoint (k : G) X : R.lieAlgebra) =
        involutionTraceForm R.dagger (X : A) X := by
  let u := R.toUnits (k : G)
  have hk : R.dagger (u : A) * (u : A) = 1 :=
    (R.mem_maximalCompact_iff_dagger_mul_self (k : G)).mp k.property
  have hu : R.dagger (u : A) = (↑u⁻¹ : A) := by
    rw [← mul_one (R.dagger (u : A)), ← u.mul_inv, ← mul_assoc, hk, one_mul]
  have hu' : R.dagger (↑u⁻¹ : A) = (u : A) := by rw [← hu, R.dagger.apply_apply]
  simp only [R.coe_adjoint_apply]
  change involutionTraceForm R.dagger ((u : A) * (X : A) * (↑u⁻¹ : A))
    ((u : A) * (X : A) * (↑u⁻¹ : A)) = _
  rw [mul_assoc, involutionTraceForm_mul_left, hu,
    ← mul_assoc (↑u⁻¹ : A) (u : A), u.inv_mul, one_mul,
    involutionTraceForm_mul_right, hu', mul_assoc, u.inv_mul, mul_one]

/-- In the Cartan decomposition, multiplication on either side by a compact
factor preserves the length. -/
theorem cartanLength_mul_exp_mul (k₁ k₂ : R.maximalCompact) (X : R.pSpace) :
    R.cartanLength ((k₁ : G) * R.exp (X : R.lieAlgebra) * (k₂ : G)) =
      R.cartanLength (R.exp (X : R.lieAlgebra)) := by
  let Y : R.pSpace := ⟨R.adjoint ((k₂ : G)⁻¹) (X : R.lieAlgebra),
    adjoint_mem_pSpace R k₂⁻¹ X.property⟩
  have hleft : (k₁ : G) * R.exp (X : R.lieAlgebra) * (k₂ : G) =
      R.cartanMap (k₁ * k₂, Y) := by
    simp only [R.cartanMap_apply, Subgroup.coe_mul, Y, R.exp_adjoint_eq,
      inv_inv, mul_assoc, mul_inv_cancel_left]
  have hright : R.exp (X : R.lieAlgebra) = R.cartanMap (1, X) := by simp
  rw [hleft, hright, R.cartanLength_cartanMap, R.cartanLength_cartanMap]
  simp only [R.cartanLength_trace_eq_half_form, Y]
  exact congrArg (fun t : ℝ => Real.sqrt (t / 2)) (R.traceForm_adjoint_compact k₂⁻¹ X)

private theorem norm_le_mul_of_pos_homogeneous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {f : E → ℝ} (hf : Continuous f)
    (hsmul : ∀ (t : ℝ), 0 ≤ t → ∀ x, f (t • x) = t * f x)
    (hpos : ∀ x ≠ 0, 0 < f x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ‖x‖ ≤ C * f x := by
  let U := sphere (0 : E) 1
  have hU : IsCompact U := isCompact_sphere _ _
  have hf0 : f 0 = 0 := by simpa only [zero_smul, zero_mul] using hsmul 0 le_rfl 0
  have hnormalize {x : E} (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ U := by
    have hp := norm_pos_iff.mpr hx
    rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
      inv_mul_cancel₀ hp.ne']
  by_cases hn : U.Nonempty
  · obtain ⟨x₀, hx₀, hmin⟩ := hU.exists_isMinOn hn hf.continuousOn
    have hn₀ : ‖x₀‖ = 1 := by simpa only [U, mem_sphere, dist_zero_right] using hx₀
    have h₀ := hpos x₀ (by intro h; simp [h] at hn₀)
    refine ⟨(f x₀)⁻¹, inv_pos.mpr h₀, fun x => ?_⟩
    by_cases hz : x = 0
    · simp [hz, hf0]
    have hp := norm_pos_iff.mpr hz
    have hle : f x₀ ≤ f (‖x‖⁻¹ • x) := hmin (hnormalize hz)
    rw [hsmul _ (inv_nonneg.mpr hp.le), ← div_eq_inv_mul, le_div_iff₀ hp] at hle
    rwa [← div_eq_inv_mul, le_div_iff₀ h₀, mul_comm]
  · refine ⟨1, zero_lt_one, fun x => ?_⟩
    have hz : x = 0 := by
      by_contra h
      exact hn ⟨_, hnormalize h⟩
    simp [hz, hf0]

theorem cartanLength_exp_eq_sqrt_traceForm (X : R.pSpace) :
    R.cartanLength (R.exp (X : R.lieAlgebra)) =
      Real.sqrt (involutionTraceForm R.dagger (X : R.lieAlgebra) (X : R.lieAlgebra) / 2) := by
  rw [show R.exp (X : R.lieAlgebra) = R.cartanMap (1, X) by simp,
    R.cartanLength_cartanMap, R.cartanLength_trace_eq_half_form]

theorem exists_norm_le_mul_cartanLength_exp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] (e : E →L[ℝ] R.pSpace) (he : Function.Injective e) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ‖x‖ ≤ C * R.cartanLength (R.exp (e x : R.lieAlgebra)) := by
  let f (x : E) := R.cartanLength (R.exp (e x : R.lieAlgebra))
  have hf : Continuous f := R.continuous_cartanLength_of_traceForm.comp
    (R.continuous_exp.comp (continuous_subtype_val.comp e.continuous))
  apply norm_le_mul_of_pos_homogeneous hf
  · intro t ht x
    dsimp only [f]
    rw [R.cartanLength_exp_eq_sqrt_traceForm, R.cartanLength_exp_eq_sqrt_traceForm, map_smul]
    simp only [SetLike.val_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [show t * (t * involutionTraceForm R.dagger (e x : R.lieAlgebra)
        (e x : R.lieAlgebra)) / 2 =
      (t * t) * (involutionTraceForm R.dagger (e x : R.lieAlgebra) (e x : R.lieAlgebra) / 2)
        by ring,
      Real.sqrt_mul (mul_nonneg ht ht), Real.sqrt_mul_self ht]
  · intro x hx
    dsimp only [f]
    rw [R.cartanLength_exp_eq_sqrt_traceForm]
    refine Real.sqrt_pos.2 (div_pos (involutionTraceForm_self_pos R.dagger_isPositive ?_) (by norm_num))
    intro h
    apply hx
    apply he
    rw [map_zero]
    exact Subtype.ext (Subtype.ext h)

end Langlands.RealReductive.RealReductiveGroup
