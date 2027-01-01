import Langlands.Group.GL.WeightChamber
import Langlands.Group.GL.PowerChamberProof

/-! # The two separating scales for integral weights -/

open Filter Topology
namespace Langlands.GeneralLinear.BlockShape
universe u
namespace Threshold

variable {K : Type u} [NormedField K] {π : Kˣ} {M : ℤ}

private theorem pos (x : Kˣ) : 0 < ‖(x : K)‖ := norm_pos_iff.mpr x.ne_zero

private theorem middle (hπ : ‖(π : K)‖ < 1) (hM : 0 ≤ M)
    (t : Kˣ) (ht : ‖(t : K)‖ = 1) : NormBand π M 0 t := by
  refine ⟨by omega, hM, fun _ => ?_, fun _ => ?_⟩
  · rw [ht, ← zpow_zero ‖(π : K)‖]
    exact zpow_right_strictAnti₀ (pos π) hπ (by omega)
  · simpa only [ht, mul_zero, zero_add, zpow_one] using hπ

private theorem inverse (π : Kˣ) (M : ℤ) (t : Kˣ) (m : ℤ) :
    NormBand π M m t⁻¹ ↔ NormBand π M (-m) t := by
  have hp := pos π
  have ht := pos t
  unfold NormBand
  rw [Units.val_inv_eq_inv_val, norm_inv,
    show 2 * m - 1 = -(2 * -m + 1) by omega,
    show 2 * m + 1 = -(2 * -m - 1) by omega, zpow_neg, zpow_neg,
    inv_lt_inv₀ ht (by positivity), inv_lt_inv₀ (by positivity) ht]
  simp only [show -M ≤ -m ↔ m ≤ M by omega, show -m ≤ M ↔ -M ≤ m by omega,
    show -M < -m ↔ m < M by omega, show -m < M ↔ -M < m by omega]
  tauto

private theorem le_weight (hπ : ‖(π : K)‖ < 1) {t : Kˣ} {i j : ℤ}
    (hi : NormBand π M i t) (hj : NormBand π M j t) : i ≤ j := by
  by_contra! h
  have h₁ := hi.2.2.1 (hj.1.trans_lt h)
  have h₂ := hj.2.2.2 (h.trans_le hi.2.1)
  exact (not_lt_of_ge (zpow_right_anti₀ (pos π) hπ.le
    (show 2 * j + 1 ≤ 2 * i - 1 by omega))) (h₂.trans h₁)

private theorem forward (π t : Kˣ) (z : ℤ) :
    Tendsto (fun l : ℕ => ((π ^ z * t : Kˣ) : K) ^ l) atTop (𝓝 0) ↔
      ‖(t : K)‖ < ‖(π : K)‖ ^ (-z) := by
  have hp := pos π
  rw [tendsto_pow_atTop_nhds_zero_iff_norm_lt_one, Units.val_mul, Units.val_zpow_eq_zpow_val,
    norm_mul, norm_zpow, ← inv_mul_lt_one₀ (show 0 < ‖(π : K)‖ ^ (-z) by positivity),
    zpow_neg, inv_inv]

private theorem backward (π t : Kˣ) (z : ℤ) :
    Tendsto (fun l : ℕ => (((π ^ z)⁻¹ * t⁻¹ : Kˣ) : K) ^ l) atTop (𝓝 0) ↔
      ‖(π : K)‖ ^ (-z) < ‖(t : K)‖ := by
  rw [← zpow_neg, tendsto_pow_atTop_nhds_zero_iff_norm_lt_one, Units.val_mul,
    Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, norm_mul, norm_inv,
    norm_zpow, mul_comm, inv_mul_lt_one₀ (pos t)]

variable {n : ℕ} {B : BlockShape n} {w : Fin B.length → ℤ}

private theorem bands (hπ : ‖(π : K)‖ < 1) (hw : StrictAnti w)
    (hb : ∀ i, -M ≤ w i ∧ w i ≤ M) (hl : ∀ i, -M < w i → ∃ j, i < j)
    (hr : ∀ i, w i < M → ∃ j, j < i) (i : Fin B.length) (t : Kˣ) :
    NormBand π M (w i) t ↔
      B.PowerBand (fun i _ => π ^ (1 - 2 * w i)) i t ∧
      B.PowerBand (fun _ j => π ^ (-1 - 2 * w j)) i t := by
  simp only [PowerBand, forward, backward, neg_sub, sub_neg_eq_add]
  have ha := zpow_right_anti₀ (pos π) hπ.le
  constructor
  · rintro ⟨_, _, hu, hd⟩
    refine ⟨⟨fun j hij => ?_, fun j hji => ?_⟩, ⟨fun j hij => ?_, fun j hji => ?_⟩⟩
    · exact hu ((hb j).1.trans_lt (hw hij))
    · have h := hw hji
      exact lt_of_le_of_lt (ha (show 2 * w i + 1 ≤ 2 * w j - 1 by omega))
        (hd (h.trans_le (hb j).2))
    · have h := hw hij
      exact lt_of_lt_of_le (hu ((hb j).1.trans_lt h))
        (ha (show 2 * w j + 1 ≤ 2 * w i - 1 by omega))
    · exact hd ((hw hji).trans_le (hb j).2)
  · rintro ⟨⟨hu, _⟩, ⟨_, hd⟩⟩
    refine ⟨(hb i).1, (hb i).2, fun h => ?_, fun h => ?_⟩
    · obtain ⟨j, hj⟩ := hl i h
      exact hu j hj
    · obtain ⟨j, hj⟩ := hr i h
      exact hd j hj

private theorem transversal (g : GeneralLinear n K) :
    ∃ σ : Equiv.Perm (Fin n), ∀ p, g p (σ p) ≠ 0 := by
  have hg := Matrix.GeneralLinearGroup.det_ne_zero g
  rw [Matrix.det_apply] at hg
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
  have hn : ∏ i, g (σ i) i ≠ 0 := fun h => hσ (by rw [h, smul_zero])
  refine ⟨σ.symm, fun p => ?_⟩
  simpa only [Equiv.apply_symm_apply] using
    Finset.prod_ne_zero_iff.mp hn (σ.symm p) (Finset.mem_univ _)

end Threshold
open Threshold

/-- Two power tests give the required norm bounds at every weight. -/
theorem weightChamber : WeightChamberStatement.{u} := by
  intro K _ π hπ M hM
  refine ⟨middle hπ hM, inverse π M, fun _ _ _ hi hj =>
    le_antisymm (le_weight hπ hi hj) (le_weight hπ hj hi), ?_⟩
  intro n B w hw hb hl hr
  have lo := powerChamber B (fun i _ => π ^ (1 - 2 * w i))
  have hi := powerChamber B (fun _ j => π ^ (-1 - 2 * w j))
  constructor
  · intro x hx
    have l := lo.1 x hx.1
    have h := hi.1 x hx.2
    exact ⟨fun g hg => ⟨l.1 g hg, h.1 g hg⟩, fun y hy => l.2.1 y hy.1, l.2.2⟩
  intro d D hd
  have l := lo.2 d D hd
  have h := hi.2 d D hd
  have he := bands hπ hw hb hl hr
  constructor
  · simp only [WeightChamber, l.1, h.1, he, forall_and]
  intro x hx g hxd
  have hg (p q) (hpq : g p q ≠ 0) : NormBand π M (w (B.coordinateBlock p)) (d q) :=
    (he _ _).mpr ⟨(l.2 x hx.1 g hxd).1 p q hpq, (h.2 x hx.2 g hxd).1 p q hpq⟩
  obtain ⟨σ, hσ⟩ := transversal g
  exact ⟨hg, σ, fun p => hg _ _ (hσ p)⟩

end Langlands.GeneralLinear.BlockShape
