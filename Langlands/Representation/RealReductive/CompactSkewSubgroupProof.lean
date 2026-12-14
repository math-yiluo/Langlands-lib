import Langlands.Representation.RealReductive.CompactSkewSubgroupStatement
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

open Langlands.LinearLieGroup NormedSpace Set Metric

set_option autoImplicit false

namespace Langlands.RealReductive

universe u

variable {A : Type u} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [FiniteDimensional ℝ A]

namespace SkewSubgroup

variable (B : A →ₗ[ℝ] A →ₗ[ℝ] ℝ)

omit [CompleteSpace A] in
private theorem compact_sublevel (hp : ∀ y : A, y ≠ 0 → 0 < B y y) (r : ℝ) :
    IsCompact {x : A | B x x ≤ r} := by
  have := FiniteDimensional.proper ℝ A
  let q := fun x => B x x
  have hq : Continuous q := B.toContinuousBilinearMap.continuous₂.comp
    (continuous_id.prodMk continuous_id)
  have hpos (x : A) (hx : x ∈ sphere (0 : A) 1) : 0 < q x := by
    apply hp
    intro hz
    have := mem_sphere_zero_iff_norm.mp hx
    simp [hz] at this
  obtain ⟨c,hc,h⟩ := (isCompact_sphere _ _).exists_forall_le' hq.continuousOn hpos
  refine (isCompact_closedBall (0 : A) (Real.sqrt (r / c))).of_isClosed_subset
    (isClosed_le hq continuous_const) ?_
  intro x hx
  rw [mem_closedBall_zero_iff]
  by_cases hz : x = 0
  · simp [hz, Real.sqrt_nonneg]
  have hn := norm_ne_zero_iff.mpr hz
  let y : A := ‖x‖⁻¹ • x
  have hy : y ∈ sphere (0 : A) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), inv_mul_cancel₀ hn]
  have hs : ‖x‖ • y = x := smul_inv_smul₀ hn x
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ hc]
  refine (mul_le_mul_of_nonneg_left (h y hy) (sq_nonneg ‖x‖)).trans ?_
  calc
    _ = q (‖x‖ • y) := by simp [q, pow_two, mul_assoc]
    _ = q x := by rw [hs]
    _ ≤ _ := hx

private theorem compact_preservers (hp : ∀ y : A, y ≠ 0 → 0 < B y y) :
    IsCompact {g : Aˣ | ∀ y, B (g.val * y) (g.val * y) = B y y} := by
  let S := {g : A | ∀ y, B (g * y) (g * y) = B y y}
  have he : Units.val '' {g : Aˣ | ∀ y, B (g.val * y) (g.val * y) = B y y} = S := by
    ext x
    constructor
    · rintro ⟨g,hg,rfl⟩
      exact hg
    · intro hx
      have hi : Function.Injective (LinearMap.mulLeft ℝ x) := by
        apply LinearMap.ker_eq_bot.mp
        apply LinearMap.ker_eq_bot'.mpr
        intro y hy
        change x * y = 0 at hy
        by_contra hn
        have h := hx y
        rw [hy, map_zero] at h
        exact (hp _ hn).ne h
      have hu : IsUnit x := IsUnit.isUnit_iff_mulLeft_bijective.mpr
        ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
      exact ⟨hu.unit, hx, rfl⟩
  rw [Units.isOpenEmbedding_val.toIsEmbedding.isCompact_iff, he]
  refine (compact_sublevel B hp (B 1 1)).of_isClosed_subset ?_ ?_
  · have eq : S = ⋂ y : A, {x : A | B (x*y) (x*y) = B y y} := by ext; simp [S]
    rw [eq]
    refine isClosed_iInter fun y => isClosed_eq ?_ continuous_const
    exact B.toContinuousBilinearMap.continuous₂.comp
      ((continuous_id.mul continuous_const).prodMk (continuous_id.mul continuous_const))
  · intro x hx
    simpa using (hx 1).le

omit [FiniteDimensional ℝ A] in
private theorem orbit_deriv (b : A →L[ℝ] A →L[ℝ] ℝ) (X y : A) (t : ℝ) :
    let z := exp (t • X) * y
    HasDerivAt (fun s : ℝ => b (exp (s • X) * y) (exp (s • X) * y))
      (b (X * z) z + b z (X * z)) t := by
  have h := (hasDerivAt_exp_smul_const' X t).mul_const y
  rw [mul_assoc] at h
  exact (b.hasFDerivAt.comp_hasDerivAt t h).clm_apply h

private theorem skew_iff (X : A) :
    (∀ t : ℝ, ∀ y : A, B (exp (t • X) * y) (exp (t • X) * y) = B y y) ↔
    ∀ y : A, B (X*y) y + B y (X*y) = 0 := by
  constructor
  · intro h y
    have he : (fun t : ℝ => B.toContinuousBilinearMap (exp (t • X) * y) (exp (t • X) * y)) =
        fun _ => B y y := funext (fun t => h t y)
    have hd := (orbit_deriv B.toContinuousBilinearMap X y 0).deriv
    rw [he] at hd
    simpa using hd.symm
  · intro h t y
    let f := fun t : ℝ => B (exp (t • X) * y) (exp (t • X) * y)
    have hd (s : ℝ) : HasDerivAt f 0 s := by
      rw [← h (exp (s • X) * y)]
      exact orbit_deriv B.toContinuousBilinearMap X y s
    have he : f t = f 0 := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t 0
    simpa [f] using he

end SkewSubgroup

open SkewSubgroup

/-- The isometries of a positive quadratic form in a closed linear group form
a compact subgroup with Lie algebra given by the skew condition. -/
theorem compactSkewSubgroup (G : Subgroup Aˣ) : CompactSkewSubgroupStatement G := by
  intro hG B hp
  let H : Subgroup Aˣ := {
    carrier := {g : Aˣ | ∀ y, B (g.val * y) (g.val * y) = B y y}
    one_mem' := by intro y; simp
    mul_mem' := by
      intro g h hg hh y
      rw [Units.val_mul, mul_assoc, hg, hh]
    inv_mem' := by
      intro g hg y
      simpa using (hg ((g⁻¹ : Aˣ).val * y)).symm }
  have hK : IsCompact (↑(G ⊓ H) : Set Aˣ) := (compact_preservers B hp).inter_left hG
  refine ⟨G ⊓ H, hK, inf_le_left, fun _ => Iff.rfl, fun X => ?_⟩
  rw [mem_lieSubmodule, mem_lieSubmodule, ← skew_iff]
  exact forall_and

end Langlands.RealReductive
