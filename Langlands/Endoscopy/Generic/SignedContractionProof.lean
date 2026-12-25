import Langlands.Endoscopy.Generic.SignedContraction
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Operator.Basic

/-! # Contraction estimates under a linear change of matrix coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Filter GeneralLinear
open scoped _root_.Topology
universe f e y
namespace SignedContraction

variable {F : Type f} [NontriviallyNormedField F]
    {E : Type e} [NontriviallyNormedField E] [NormedAlgebra F E]
    {n : ℕ} {a : Fˣ →* GeneralLinear n E}
    (ha : ∀ (t : Fˣ) (X : Matrix (Fin n) (Fin n) E) j k,
      ((a t).val * X * ((a t)⁻¹).val) j k =
        ((t ^ (2 * j.val) / t ^ (2 * k.val) : Fˣ) : F) • X j k)
include ha

private theorem entry (t : Fˣ) (X : Matrix (Fin n) (Fin n) E) (j k : Fin n) (h : j ≤ k) :
    (((a t)⁻¹).val * X * (a t).val) j k = (t : F) ^ (2*k.val - 2*j.val) • X j k := by
  have hx := ha t⁻¹ X j k
  rw [map_inv, inv_inv, inv_pow, inv_pow, inv_div_inv, Units.val_div_eq_div_val,
    Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, div_eq_mul_inv,
    ← pow_sub₀ _ t.ne_zero (Nat.mul_le_mul_left 2 h)] at hx
  exact hx

open scoped _root_.Matrix.Norms.Operator in
private theorem contracts [CompleteSpace E] (s : Fˣ) (hs : ‖(s : F)‖ < 1)
    (u : upperUnipotent n E) :
    Tendsto (fun m : ℕ => (a (s ^ m))⁻¹ * u.val * a (s ^ m)) atTop (𝓝 1) := by
  have : CompleteSpace (Matrix (Fin n) (Fin n) E) :=
    inferInstanceAs (CompleteSpace (Fin n → Fin n → E))
  have hj : Topology.IsEmbedding (fun g : GeneralLinear n E => g.val) :=
    Units.isOpenEmbedding_val.isEmbedding
  apply hj.tendsto_nhds_iff.mpr
  change Tendsto (fun m : ℕ => ((a (s ^ m))⁻¹).val * u.val.val * (a (s ^ m)).val)
    atTop (𝓝 (1 : Matrix (Fin n) (Fin n) E))
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_pi_nhds.mpr
  intro k
  have he (t : Fˣ) : (((a t)⁻¹).val * u.val.val * (a t).val) j k =
      ((t⁻¹ ^ (2*j.val) / t⁻¹ ^ (2*k.val) : Fˣ) : F) • u.val j k := by
    simpa only [map_inv, inv_inv] using ha t⁻¹ u.val.val j k
  rcases lt_trichotomy j k with h | rfl | h
  · have ht : Tendsto (fun m : ℕ => ((s ^ m : Fˣ) : F)) atTop (𝓝 0) := by
      simp only [Units.val_pow_eq_pow_val]
      exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one hs
    rw [Matrix.one_apply_ne h.ne]
    have hjk : j.val < k.val := h
    have hp := (ht.pow (2*k.val - 2*j.val)).smul_const (u.val j k)
    rw [zero_pow (by omega), zero_smul] at hp
    exact hp.congr' (Eventually.of_forall fun m => (entry ha (s ^ m) u.val.val j k h.le).symm)
  · have hu : u.val j j = 1 := u.property.2 j
    simp only [he, div_self', Units.val_one, one_smul, hu, Matrix.one_apply_eq]
    exact tendsto_const_nhds
  · have hu : u.val j k = 0 := u.property.1 h
    simp only [he, hu, smul_zero, Matrix.one_apply_ne h.ne']
    exact tendsto_const_nhds

open scoped _root_.Matrix.Norms.Elementwise

private theorem estimates (t : Fˣ) (ht : ‖(t : F)‖ ≤ 1) (X : Matrix (Fin n) (Fin n) E) :
    ((∀ j k, k ≤ j → X j k = 0) → ‖(a t⁻¹).val * X * ((a t⁻¹)⁻¹).val‖ ≤ ‖(t : F)‖ ^ 2 * ‖X‖) ∧
    ((∀ j k, j < k → X j k = 0) → ‖(a t).val * X * ((a t)⁻¹).val‖ ≤ ‖X‖) := by
  constructor
  · intro h
    apply (Matrix.norm_le_iff (by positivity)).mpr
    intro j k
    rcases le_or_gt k j with hkj | hjk
    · rw [ha, h j k hkj, smul_zero, norm_zero]; positivity
    rw [map_inv, inv_inv, entry ha t X j k hjk.le, norm_smul, norm_pow]
    have hj : j.val < k.val := hjk
    exact mul_le_mul (pow_le_pow_of_le_one (norm_nonneg _) ht (by omega))
      (Matrix.norm_entry_le_entrywise_sup_norm X) (norm_nonneg _) (sq_nonneg _)
  · intro h
    apply (Matrix.norm_le_iff (norm_nonneg _)).mpr
    intro j k
    rw [ha]
    rcases lt_or_ge j k with hjk | hkj
    · rw [h j k hjk, smul_zero, norm_zero]; exact norm_nonneg _
    rw [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
      div_eq_mul_inv, ← pow_sub₀ _ t.ne_zero (Nat.mul_le_mul_left 2 hkj), norm_smul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht)).trans
      (Matrix.norm_entry_le_entrywise_sup_norm X)

omit ha in
private theorem comparison {K : Type f} [NontriviallyNormedField K]
    {Y : Type y} [NormedAddCommGroup Y] [NormedSpace K Y]
    {M : Type e} [NormedAddCommGroup M] [NormedSpace K M]
    (i : Y ≃L[K] M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : Y) (x : M) (d : ℝ), 0 ≤ d →
      ‖x‖ ≤ d * ‖i y‖ → ‖i.symm x‖ ≤ d * (C * ‖y‖) := by
  let l := i.toContinuousLinearMap
  let r := i.symm.toContinuousLinearMap
  let C := ‖r‖ * ‖l‖ + 1
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro y x d hd h
  refine (r.le_opNorm_of_le h).trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hd
  calc
    _ ≤ ‖r‖ * (‖l‖ * ‖y‖) := mul_le_mul_of_nonneg_left (l.le_opNorm y) (norm_nonneg _)
    _ ≤ C * ‖y‖ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

end SignedContraction

open scoped _root_.Matrix.Norms.Elementwise
open SignedContraction in
theorem signedContraction : SignedContractionStatement.{f,e,y} := by
  intro F _ E _ _ _ Y _ _ n i a ha
  let M := Matrix (Fin n) (Fin n) E
  let b (t : Fˣ) : M →L[F] M := {
    toFun := fun X => (a t).val * X * ((a t)⁻¹).val
    map_add' := by intro X Z; rw [mul_add, add_mul]
    map_smul' := by intro c X; rw [mul_smul_comm, smul_mul_assoc]; rfl
    cont := (continuous_const.mul continuous_id).mul continuous_const }
  let l : Y →L[F] M := i.toContinuousLinearMap
  let r : M →L[F] Y := i.symm.toContinuousLinearMap
  let D (t : Fˣ) := r.comp ((b t).comp l)
  obtain ⟨C, hC, hbound⟩ := comparison i
  refine ⟨contracts ha, D, C, hC, fun t y => i.apply_symm_apply _, ?_⟩
  intro t ht y
  obtain ⟨hu,hq⟩ := estimates ha t ht (i y)
  constructor
  · intro h
    exact hbound y _ _ (sq_nonneg _) (hu h)
  · intro h
    have h1 := hbound y _ 1 zero_le_one (le_trans (hq h) (one_mul _).symm.le)
    rw [one_mul] at h1
    exact h1

end Langlands.Endoscopy.Generic
