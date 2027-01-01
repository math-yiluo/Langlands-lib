import Langlands.Group.GL.WeightRay
import Langlands.BaseChange.LeviNormDescent
import Mathlib.Analysis.Matrix.Normed

/-! # Uniform entry of compact Levi sets into weight chambers -/

open Filter Topology
namespace Langlands.GeneralLinear.BlockShape
open scoped Matrix.Norms.Operator
universe u v
namespace Ray

variable {K : Type u} [NormedField K] {n : ℕ} {B : BlockShape n}
    {x : GeneralLinear n K} {i : Fin B.length} {b : Kˣ}
local notation "G" => GeneralLinear n K
local notation "M" => Matrix (Fin n) (Fin n) K

section Extension
variable {L : Type v} [NormedField L] (f : K →+* L) (hf : IsEmbedding f)
include hf

private theorem decay_map :
    B.Decays (Matrix.GeneralLinearGroup.map f x) i (Units.map f.toMonoidHom b) ↔
      B.Decays x i b := by
  unfold Decays
  refine forall_congr' fun p => forall_congr' fun _ => forall_congr' fun q => ?_
  conv_rhs => rw [hf.tendsto_nhds_iff]
  simp only [Function.comp_def, map_zero, map_mul, map_pow f, ← map_pow
    (Matrix.GeneralLinearGroup.map f), Matrix.GeneralLinearGroup.map_apply, Units.coe_map,
    RingHom.toMonoidHom_eq_coe]
  rfl

private theorem chamber_map (a : Fin B.length → Fin B.length → Kˣ) :
    B.PowerChamber (fun i j => Units.map f.toMonoidHom (a i j))
      (Matrix.GeneralLinearGroup.map f x) ↔ B.PowerChamber a x := by
  have h : Matrix.GeneralLinearGroup.map f x ∈ B.leviSubgroup L ↔ x ∈ B.leviSubgroup K := by
    rw [BaseChange.mem_leviSubgroup_iff_offBlock_eq_zero,
      BaseChange.mem_leviSubgroup_iff_offBlock_eq_zero]
    simp only [Matrix.GeneralLinearGroup.map_apply, map_eq_zero]
  simp only [PowerChamber, h, ← map_inv, decay_map f hf]

end Extension

private theorem commutes (hx : x ∈ B.leviSubgroup K) (a : Fin B.length → Kˣ) :
    Commute (B.blockScalar K a) x := by
  obtain ⟨m, rfl⟩ := hx
  exact (map_mul (B.leviEmbedding K) _ m).symm.trans
    ((congrArg (B.leviEmbedding K) (B.blockScalarLevi_commute K a m)).trans
      (map_mul (B.leviEmbedding K) m _))

private theorem small (hx : x ∈ B.leviSubgroup K) {a : Fin B.length → Kˣ}
    (h : ‖((b * a i : Kˣ) : K)‖ * ‖x.val‖ < 1) :
    B.Decays (B.blockScalar K a * x) i b := by
  intro p hp q
  have hn : ‖((b * a i : Kˣ) : K) • x.val‖ < 1 :=
    lt_of_le_of_lt (norm_smul_le _ _) h
  have ht := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hn
  have hc : Continuous (fun z : M => z p q) := continuous_id.matrix_elem p q
  have he := (hc.tendsto _).comp ht
  change Tendsto (fun l : ℕ => ((((b * a i : Kˣ) : K) • x.val) ^ l) p q) atTop
    (𝓝 (0 : K)) at he
  apply he.congr'
  refine Eventually.of_forall fun l => ?_
  dsimp only
  rw [(commutes hx a).mul_pow, ← map_pow, Units.val_mul, Units.val_mul, B.coe_blockScalar,
    Matrix.diagonal_mul, smul_pow, Matrix.smul_apply, smul_eq_mul, mul_pow,
    mul_assoc, Pi.pow_apply, Units.val_pow_eq_pow_val]
  change _ = (b : K) ^ l * ((a (B.coordinateBlock p) : K) ^ l * (x ^ l) p q)
  rw [hp]
  rfl

private theorem bound {r : Kˣ} (hr : ‖(r : K)‖ < 1) {u v : ℤ} (hu : 1 ≤ u + v)
    (hx : ‖(r : K)‖ * ‖x.val‖ < 1) :
    ‖((r ^ u * r ^ v : Kˣ) : K)‖ * ‖x.val‖ < 1 := by
  rw [← zpow_add, Units.val_zpow_eq_zpow_val, norm_zpow]
  apply lt_of_le_of_lt _ hx
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa only [zpow_one] using
    zpow_right_anti₀ (norm_pos_iff.mpr r.ne_zero) hr.le hu

private theorem test {r : Kˣ} (hr : ‖(r : K)‖ < 1) (w : Fin B.length → ℤ)
    (hx : x ∈ B.leviSubgroup K) (hs : ‖(r : K)‖ * ‖x.val‖ < 1)
    (ht : ‖(r : K)‖ * ‖(x⁻¹).val‖ < 1) (z : Fin B.length → Fin B.length → ℤ)
    (hz : ∀ i j, i < j → 1 ≤ z i j + 2 * w i ∧ 1 ≤ -z i j + -(2 * w j)) :
    B.PowerChamber (fun i j => r ^ z i j)
      (B.blockScalar K (fun i => r ^ (2 * w i)) * x) := by
  refine ⟨(B.leviSubgroup K).mul_mem (B.blockScalar_mem_leviSubgroup K _) hx, ?_⟩
  intro i j hij
  constructor
  · exact small hx (bound hr (hz i j hij).1 hs)
  · rw [(commutes hx _).eq, mul_inv_rev, ← B.blockScalar_inv, ← zpow_neg]
    apply small ((B.leviSubgroup K).inv_mem hx)
    rw [Pi.inv_apply, ← zpow_neg]
    exact bound hr (hz i j hij).2 ht

private theorem uniform (π : Kˣ) (hπ : ‖(π : K)‖ < 1)
    (S : Set G) (hS : IsCompact S) (f : G → M) (hf : Continuous f) :
    ∀ᶠ k : ℕ in atTop, ∀ x ∈ S, ‖((π ^ k : Kˣ) : K)‖ * ‖f x‖ < 1 := by
  obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn hf.continuousOn
  have ht := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hπ).norm.mul_const C
  rw [norm_zero, zero_mul] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by exact zero_lt_one))]
    with k hk
  intro x hx
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hC x hx) (norm_nonneg _)) hk

end Ray
open Ray

/-- Field extension preserves the tests, and a central ray carries the
entire compact set into the chambers from some common depth on. -/
theorem weightRay : WeightRayStatement.{u,v} := by
  intro K _ n B w π
  constructor
  · intro L _ f hf x
    unfold WeightChamber
    simp only [← map_zpow]
    exact and_congr (chamber_map f hf _) (chamber_map f hf _)
  intro hπ hw S hS hL
  filter_upwards [uniform π hπ S hS (fun x => x.val) Units.continuous_val,
    uniform π hπ S hS (fun x => (x⁻¹).val) (Units.continuous_val.comp continuous_inv),
    eventually_gt_atTop 0] with k hs ht hk
  intro x hx
  have hr : ‖((π ^ k : Kˣ) : K)‖ < 1 := by
    rw [Units.val_pow_eq_pow_val, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hπ hk.ne'
  have he : B.blockScalar K (fun i => π ^ (2 * w i)) ^ k =
      B.blockScalar K (fun i => (π ^ k) ^ (2 * w i)) := by
    rw [← map_pow]
    congr 1
    funext i
    rw [Pi.pow_apply, ← zpow_natCast, ← zpow_natCast π, ← zpow_mul, ← zpow_mul,
      mul_comm]
  rw [he]
  constructor
  · apply test hr w (hL hx) (hs x hx) (ht x hx)
    intro i j hij
    have := hw hij
    omega
  · apply test hr w (hL hx) (hs x hx) (ht x hx)
    intro i j hij
    have := hw hij
    omega

end Langlands.GeneralLinear.BlockShape
