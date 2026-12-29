import Langlands.Endoscopy.LieGlobal.ChamberMajorant

/-! # A lattice majorant for torus translates on elliptic support -/

noncomputable section

namespace Langlands.Endoscopy.LieGlobal

open Global Global.RankinSelbergGlobal Global.RankinSelbergGlobal.EqualAnalytic
  Automorphic.CuspidalWhittaker NumberField
open scoped Classical

universe u

variable {k : Type u} [Field k] [NumberField k] {n : ℕ}

private def scaledRow (x : Fin n → ℝ) (C : RatRow k n) : RowVector k n :=
  ratRow k n C * (AdelicGL.ofInfinite k n (torInf k n x)).val

private theorem scalar_bound {A δ Y t : ℝ} (D : ℕ) (hA : 0 ≤ A) (hδ : 0 < δ)
    (hY : 0 ≤ Y) (ht : 0 ≤ t) (htY : t * δ ≤ Y) :
    A * (1 + t) ^ D * Y ≤ A * (1 + δ⁻¹) ^ D * (1 + Y) ^ (D + 1) := by
  have h : 1 + t ≤ (1 + δ⁻¹) * (1 + Y) := by
    have ht' : t ≤ Y * δ⁻¹ := by rw [← div_eq_mul_inv]; exact (le_div_iff₀ hδ).mpr htY
    have hi := inv_pos.mpr hδ
    linarith
  calc
    _ ≤ A * ((1 + δ⁻¹) * (1 + Y)) ^ D * (1 + Y) := by gcongr; linarith
    _ = _ := by rw [mul_pow, pow_succ]; ring

private theorem unscale_bound {d : 𝓞 k} {A δ : ℝ} {D : ℕ}
    (hA : 0 ≤ A) (hδ : 0 < δ)
    (hmin : ∀ ξ ∈ IntegralRows k 1 d, ξ ≠ 0 → δ ≤ ‖rowEmbedding k 1 ξ‖)
    {x : Fin n → ℝ} {C : RatRow k n} (hC : ratRowVec k n C ∈ IntegralRows k n d)
    (hx : controlledWeights A D x C) :
    1 + ‖rowEmbedding k n (ratRowVec k n C)‖ ≤
      (1 + A * (1 + δ⁻¹) ^ D) * (1 + ‖archimedeanCoordinates k n (scaledRow x C)‖) ^ (D + 1) := by
  let Y := ‖archimedeanCoordinates k n (scaledRow x C)‖
  have hY : 0 ≤ Y := norm_nonneg _
  have hscaled (i : Fin n) : Real.exp (x i) * ‖mixedEmbedding k (C 0 i)‖ ≤ Y := by
    have h := norm_le_pi_norm (archimedeanCoordinates k n (scaledRow x C)) i
    rw [scaledRow, archimedeanCoordinates_ratRow_mul_torInf, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)] at h
    exact h
  rw [add_mul, one_mul]
  refine add_le_add (one_le_pow₀ (le_add_of_nonneg_right hY)) ?_
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change ‖mixedEmbedding k (C 0 i)‖ ≤ _
  by_cases hi : C 0 i = 0
  · rw [hi, map_zero, norm_zero]
    positivity
  obtain ⟨j, hj, hij⟩ := hx i hi
  have hminj : δ ≤ ‖mixedEmbedding k (C 0 j)‖ := by
    have h := hmin (fun _ => C 0 j) (fun _ => hC j) (fun h => hj (congrFun h 0))
    exact h.trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => le_rfl)
  have htY := (mul_le_mul_of_nonneg_left hminj (Real.exp_pos (x j)).le).trans (hscaled j)
  calc
    _ ≤ Real.exp (-x i) * Y := by
      rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _), mul_comm]
      exact hscaled i
    _ ≤ A * (1 + Real.exp (x j)) ^ D * Y := mul_le_mul_of_nonneg_right hij hY
    _ ≤ _ := scalar_bound D hA hδ hY (Real.exp_pos _).le htY

private theorem decay_bound {Z Y P L K : ℝ} (N D : ℕ)
    (hZ : 0 ≤ Z) (hP : 0 ≤ P) (hL : 0 ≤ L)
    (h : 1 + Z ≤ L * (1 + Y) ^ (D + 1))
    (hdec : (1 + Y) ^ ((D + 1) * N) * P ≤ K) :
    P ≤ (L ^ N * |K|) * (1 + Z) ^ (-(N : ℝ)) := by
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity), mul_comm]
  calc
    _ ≤ (L * (1 + Y) ^ (D + 1)) ^ N * P :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h N) hP
    _ = L ^ N * ((1 + Y) ^ ((D + 1) * N) * P) := by rw [mul_pow, pow_mul, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hdec.trans (le_abs_self _)) (pow_nonneg hL _)

/-- A single lattice weight dominates the contributing rows throughout the chamber. -/
theorem chamberMajorant : ChamberMajorantStatement.{u} := by
  intro k _ _ n Ψ hΨ Q hQ A hA D
  let N := n * Module.finrank ℚ k + 1
  obtain ⟨d, hd, K, hsupp, hdec⟩ :=
    exists_uniform_dominated k n hΨ hQ ((D + 1) * N)
  obtain ⟨δ, hδ, hmin⟩ := exists_pos_le_norm_rowEmbedding k 1 d hd
  let L := 1 + A * (1 + δ⁻¹) ^ D
  have hL : 0 ≤ L := by unfold L; positivity
  have hsum := summable_latticeWeight k n d hd N (Nat.lt_succ_self _)
  have hnonneg (C : RatRow k n) : 0 ≤ L ^ N * |K| * latticeWeight k n d N C :=
    mul_nonneg (by positivity) (latticeWeight_nonneg k n d N C)
  refine ⟨_, hsum.mul_left (L ^ N * |K|), hnonneg, ?_⟩
  intro x q hq C hx
  by_cases hzero : Ψ (chamberRow x q C) = 0
  · rw [hzero, norm_zero]
    exact hnonneg C
  have hrow : chamberRow x q C = scaledRow x C * q.val := by
    rw [chamberRow, scaledRow, Units.val_mul, Matrix.mul_assoc]
  have hC : ratRowVec k n C ∈ IntegralRows k n d := by
    rw [hrow] at hzero
    intro j
    have h := hsupp _ q hq hzero j
    rw [scaledRow, finiteCoordinates_ratRow_mul_torInf, IsScalarTower.algebraMap_apply (𝓞 k)
      k (FiniteAdeles k) d, ← map_mul] at h
    obtain ⟨a, ha⟩ := exists_eq_algebraMap_of_integral k _ h
    exact ⟨a, ha.symm⟩
  have hb := unscale_bound hA hδ hmin hC (hx hzero)
  rw [hrow, latticeWeight, Set.indicator_of_mem hC]
  exact decay_bound N D (norm_nonneg _) (norm_nonneg _) hL hb (hdec _ _ hq)

end Langlands.Endoscopy.LieGlobal
