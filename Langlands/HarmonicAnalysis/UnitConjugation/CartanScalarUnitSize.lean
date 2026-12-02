import Langlands.Representation.Archimedean.BanachModerateGrowth
import Langlands.Analysis.Local.AffineUnitNormCutoff
import Langlands.HarmonicAnalysis.UnitConjugation.CartanScalarCoordinates

/-! # Norm bounds for scalar units with bounded exponents -/

noncomputable section

namespace Langlands.QuotientIntegration

universe v

variable {A : Type v} [NormedRing A]

theorem unitSize_le_iff {r : ℝ} (u : Aˣ) :
    Langlands.Archimedean.unitHeight u ≤ r ↔ 1 ≤ r ∧ u ∈ unitNormCutoff r :=
  max_le_iff

theorem norm_conj_le_unitSize_sq (u : Aˣ) (x : A) :
    ‖(u : A) * x * ((u⁻¹ : Aˣ) : A)‖ ≤ Langlands.Archimedean.unitHeight u ^ 2 * ‖x‖ := by
  have h := (norm_mul_le _ _).trans <|
    mul_le_mul_of_nonneg_right (norm_mul_le (u : A) x) (norm_nonneg ((u⁻¹ : Aˣ) : A))
  calc
    _ ≤ (‖(u : A)‖ * ‖x‖) * ‖((u⁻¹ : Aˣ) : A)‖ := h
    _ ≤ (Langlands.Archimedean.unitHeight u * ‖x‖) * Langlands.Archimedean.unitHeight u :=
      mul_le_mul (mul_le_mul_of_nonneg_right (Langlands.Archimedean.norm_val_le_unitHeight u) (norm_nonneg x))
        (Langlands.Archimedean.norm_inv_le_unitHeight u) (norm_nonneg _)
        (mul_nonneg (zero_le_one.trans (Langlands.Archimedean.one_le_unitHeight u)) (norm_nonneg x))
    _ = _ := by ring

end Langlands.QuotientIntegration

namespace Langlands.HarmonicAnalysis.UnitConjugation

open QuotientIntegration

universe u v w

variable (F : Type u) [NontriviallyNormedField F]
  {A : Type v} [NormedRing A] [NormedAlgebra F A] [IsUltrametricDist A]
  {I : Type w} [Fintype I] {p : I → A} (hp : CompleteOrthogonalIdempotents p)

/-- Bounded nonnegative coordinate exponents bound the size of a scalar unit. -/
def CartanScalarUnitSizeStatement
    (F : Type u) [NontriviallyNormedField F] {A : Type v} [NormedRing A] [NormedAlgebra F A]
    [IsUltrametricDist A] {I : Type w} [Fintype I] {p : I → A}
    (hp : CompleteOrthogonalIdempotents p) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (π : Fˣ), 1 ≤ ‖(π : F)‖ →
    ∀ (n : I → ℤ) (D : ℕ), (∀ i, 0 ≤ n i ∧ n i ≤ D) →
      Langlands.Archimedean.unitHeight (idempotentScalarUnits F hp (fun i => π ^ n i)) ≤ C * ‖(π : F)‖ ^ D

theorem cartanScalarUnitSize : CartanScalarUnitSizeStatement F hp := by
  let C : ℝ := 1 + ∑ i, ‖p i‖
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => norm_nonneg (p i))
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hpi (i : I) : ‖p i‖ ≤ C :=
    (Finset.single_le_sum (fun j _ => norm_nonneg (p j)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨C, hC, fun π hπ n D hn => ?_⟩
  have hPow : 1 ≤ ‖(π : F)‖ ^ D := one_le_pow₀ hπ
  have hUpper (m : I → ℤ) (hm : ∀ i, m i ≤ D) :
      ‖(idempotentScalarUnits F hp (fun i => π ^ m i) : A)‖ ≤ C * ‖(π : F)‖ ^ D := by
    rw [idempotentScalarUnits_val]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro i _
    have h := zpow_le_zpow_right₀ hπ (hm i)
    rw [zpow_natCast] at h
    rw [Units.val_zpow_eq_zpow_val]
    exact (norm_smul_le _ _).trans <| by
      rw [norm_zpow, mul_comm C]
      exact mul_le_mul h (hpi i) (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
  rw [Langlands.Archimedean.unitHeight, max_le_iff, max_le_iff]
  refine ⟨one_le_mul_of_one_le_of_one_le hC hPow, hUpper n (fun i => (hn i).2), ?_⟩
  rw [← map_inv]
  have hInv : (fun i => π ^ n i)⁻¹ = fun i => π ^ (-n i) := by
    funext i
    rw [Pi.inv_apply, zpow_neg]
  rw [hInv]
  exact hUpper (fun i => -n i) (fun i => (neg_nonpos.mpr (hn i).1).trans (Int.natCast_nonneg D))

end Langlands.HarmonicAnalysis.UnitConjugation
