import Langlands.Representation.RealReductive.CartanDecompositionProof
import Langlands.Representation.Archimedean.CompactSupportIntegratedAction
import Langlands.Representation.Archimedean.CoverSchwartzLeftTranslation
import Langlands.Representation.Archimedean.CoverSplitCoordinateGrowth

/-! # Polynomial growth of continuous Hilbert actions in the algebraic scale -/

noncomputable section
set_option autoImplicit false
open Langlands.Archimedean

namespace Langlands.RealReductive

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) (π : HilbertRepresentation.{v,b} G)

namespace RealReductiveGroup

/-- The maximum of one and the ambient norms of the element and its inverse. -/
def algebraicScale : G → ℝ := coverAlgebraicScale R (MonoidHom.id G)

theorem one_le_algebraicScale (g : G) : 1 ≤ R.algebraicScale g := le_max_left _ _

theorem continuous_algebraicScale : Continuous R.algebraicScale :=
  R.continuous_coverAlgebraicScale (MonoidHom.id G) (isFiniteCentralCover_id G)

theorem algebraicScale_exp (X : R.lieAlgebra) :
    R.algebraicScale (R.exp X) = splitExponentialHeight (X : 𝔸) := by
  simp only [algebraicScale, coverAlgebraicScale, MonoidHom.id_apply, ← map_inv,
    ← R.exp_neg, R.coe_toUnits_exp, splitExponentialHeight]
  rfl

private theorem exists_polar_bound :
    ∃ B > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∀ (k : R.maximalCompact) (X : R.pSpace),
      Real.exp (‖(X : R.lieAlgebra)‖ / B) ≤ C * R.algebraicScale ((k : G) * R.exp X) := by
  obtain ⟨B, hB, C, hC, h⟩ := R.exists_exp_div_norm_le_of_dagger_eq
  obtain ⟨D, hD⟩ := R.isCompact_maximalCompact.bddAbove_image R.continuous_algebraicScale.continuousOn
  have hD₁ : 1 ≤ D := (R.one_le_algebraicScale 1).trans (hD ⟨1, R.maximalCompact.one_mem, rfl⟩)
  refine ⟨B, hB, C * D, one_le_mul_of_one_le_of_one_le hC hD₁, fun k X => ?_⟩
  let g := (k : G) * R.exp X
  have he : R.algebraicScale (R.exp X) ≤ R.algebraicScale (k : G)⁻¹ * R.algebraicScale g := by
    have hm := coverAlgebraicScale_mul_le R (MonoidHom.id G) (k : G)⁻¹ g
    rw [show (k : G)⁻¹ * g = R.exp X from inv_mul_cancel_left _ _] at hm
    exact hm
  rw [mul_assoc]
  refine (h _ (R.mem_pSpace.mp X.property)).trans ?_
  rw [← R.algebraicScale_exp]
  exact mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_right
    (hD ⟨_, (k⁻¹ : R.maximalCompact).property, rfl⟩)
    (zero_le_one.trans (R.one_le_algebraicScale g)))) (zero_le_one.trans hC)

end RealReductiveGroup

namespace HilbertRepresentation

set_option maxHeartbeats 500000 in
private theorem exists_norm_action_exp_le (B : ℝ) (hB : 0 < B) :
    ∃ M ≥ (1 : ℝ), ∃ m : ℕ, ∀ X : R.lieAlgebra,
      ‖π.action (R.exp X)‖ ≤ M * Real.exp (‖X‖ / B) ^ m := by
  have hS := (isCompact_closedBall (0 : R.lieAlgebra) B).image R.continuous_exp
  obtain ⟨L, _, hL⟩ := exists_nonneg_opNorm_bound_on_compact π.action π.continuous_action hS
  let M := max 1 L
  have hM : 1 ≤ M := le_max_left _ _
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  obtain ⟨m, hm⟩ := exists_nat_ge (Real.log M)
  refine ⟨M, hM, m, fun X => ?_⟩
  let n := ⌊‖X‖ / B⌋₊ + 1
  have hn : 0 < (n : ℝ) := by unfold n; positivity
  have hn' : ‖X‖ / B < (n : ℝ) := by
    rw [show (n : ℝ) = (⌊‖X‖ / B⌋₊ : ℝ) + 1 by simp [n]]
    exact Nat.lt_floor_add_one _
  have hnle : (n : ℝ) ≤ ‖X‖ / B + 1 := by
    unfold n
    push_cast
    exact add_le_add_left (Nat.floor_le (div_nonneg (norm_nonneg _) hB.le)) _
  let Y := (n : ℝ)⁻¹ • X
  have hY : ‖π.action (R.exp Y)‖ ≤ M := by
    refine (hL _ ⟨Y, ?_, rfl⟩).trans (le_max_right _ _)
    unfold Y
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_inv, Nat.abs_cast, inv_mul_le_iff₀ hn]
    exact ((div_lt_iff₀ hB).mp hn').le
  have he : R.exp X = R.exp Y ^ n := by
    apply R.toUnits_injective
    apply Units.ext
    let : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
    rw [map_pow, Units.val_pow_eq_pow_val, R.coe_toUnits_exp, R.coe_toUnits_exp,
      ← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]
    simp [Y, smul_smul]
  calc
    ‖π.action (R.exp X)‖ = ‖π.action (R.exp Y) ^ n‖ := by rw [he, map_pow]
    _ ≤ ‖π.action (R.exp Y)‖ ^ n := norm_pow_le' _ (Nat.succ_pos _)
    _ ≤ M ^ n := pow_le_pow_left₀ (norm_nonneg _) hY _
    _ = Real.exp (n * Real.log M) := by rw [Real.exp_nat_mul, Real.exp_log hM₀]
    _ ≤ Real.exp (Real.log M + m * (‖X‖ / B)) := by
      apply Real.exp_le_exp.mpr
      refine (mul_le_mul_of_nonneg_right hnle (Real.log_nonneg hM)).trans ?_
      rw [add_mul, one_mul, add_comm, mul_comm (‖X‖ / B)]
      exact add_le_add_right (mul_le_mul_of_nonneg_right hm (div_nonneg (norm_nonneg _) hB.le)) _
    _ = _ := by rw [Real.exp_add, Real.exp_log hM₀, Real.exp_nat_mul]

/-- Polynomial operator norm bound for an arbitrary continuous Hilbert representation. -/
theorem exists_norm_action_algebraicScale_le :
    ∃ D ≥ (0 : ℝ), ∃ m : ℕ, ∀ g : G, ‖π.action g‖ ≤ D * R.algebraicScale g ^ m := by
  obtain ⟨B, hB, C, hC, hp⟩ := R.exists_polar_bound
  obtain ⟨M, hM, m, h⟩ := exists_norm_action_exp_le R π B hB
  obtain ⟨L, hL, hk⟩ := exists_nonneg_opNorm_bound_on_compact π.action π.continuous_action
    R.isCompact_maximalCompact
  have hM₀ := zero_le_one.trans hM
  have hC₀ := zero_le_one.trans hC
  refine ⟨L * M * C ^ m, by positivity, m, fun g => ?_⟩
  obtain ⟨e, he⟩ := (cartanDecomposition 𝔸 G R).1
  obtain ⟨⟨k, X⟩, rfl⟩ := e.surjective g
  rw [he, R.cartanMap_apply, map_mul]
  refine (norm_mul_le _ _).trans (mul_le_mul (hk _ k.property) ((h _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le (hp k X) _) hM₀))
    (norm_nonneg _) hL |>.trans ?_)
  rw [mul_pow]
  exact le_of_eq (by ring)

end HilbertRepresentation
end Langlands.RealReductive
