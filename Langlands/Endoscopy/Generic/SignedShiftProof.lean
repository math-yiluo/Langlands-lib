import Langlands.Endoscopy.Generic.SignedShift
import Langlands.Endoscopy.Tempered.SplitCentralizerProof

/-! # The signed shift and complementary triangular directions -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Shimura.KottwitzDual SplitBC.Principal
open scoped _root_.Matrix

variable {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ}

/-- The signed adjoint reverses the transposed indices and applies the field automorphism. -/
theorem signedAdjoint_entry (σ : E ≃ₐ[F] E) (X : Matrix (Fin n) (Fin n) E) (i j : Fin n) :
    signedAdjoint σ n X i j = (-1 : E) ^ i.val * (-1 : E) ^ j.val * σ (X j.rev i.rev) := by
  change (signedAntidiagonal n E * (σ.mapMatrix X)ᵀ * (signedAntidiagonal n E)ᵀ) i j = _
  rw [Matrix.mul_apply, Fintype.sum_eq_single j.rev]
  · rw [Matrix.mul_apply, Fintype.sum_eq_single i.rev]
    · simp only [Matrix.transpose_apply, signedAntidiagonal, ite_true]
      change (-1 : E) ^ i.val * σ (X j.rev i.rev) * (-1) ^ j.val = _
      ring
    · intro k hk
      simp [signedAntidiagonal, hk]
  · intro k hk
    simp [signedAntidiagonal, hk]

namespace SignedShift

private theorem skew (σ : E ≃ₐ[F] E) (d : ℕ) :
    signedAdjoint σ d (oppositeUnitShift d E) = -oppositeUnitShift d E := by
  ext i j
  rw [signedAdjoint_entry, Matrix.neg_apply]
  have he : j.rev.val = i.rev.val + 1 ↔ i.val = j.val + 1 := by
    simp only [Fin.val_rev]; omega
  simp only [oppositeUnitShift, Matrix.of_apply, he]
  split
  · rename_i hij
    rw [map_one, mul_one, hij, pow_succ, mul_right_comm, ← mul_pow, neg_one_mul, neg_neg,
      one_pow, one_mul]
  · simp

private theorem shift (n : ℕ) : Shift (oppositeUnitShift n E) := by
  intro i j
  simp [oppositeUnitShift]

private theorem index (n k : ℕ) : (oppositeUnitShift n E) ^ k = 0 ↔ n ≤ k := by
  constructor
  · intro h
    by_contra! hk
    have hn := (power (shift (E := E) n) k ⟨k,hk⟩ ⟨0,by omega⟩).mpr (by simp)
    exact hn (by rw [h]; rfl)
  · intro h
    ext i j
    by_contra hn
    have := (power (shift (E := E) n) k i j).mp hn
    omega

private theorem trace (X : Matrix (Fin (n+1)) (Fin (n+1)) E) :
    Matrix.trace (oppositeUnitShift (n+1) E * X) = ∑ i : Fin n, X i.castSucc i.succ := by
  rw [Matrix.trace, Fin.sum_univ_succ]
  simp only [Matrix.diag_apply, Matrix.mul_apply, oppositeUnitShift, Matrix.of_apply]
  rw [Finset.sum_eq_zero (fun j _ => by simp), zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_eq_single i.castSucc]
  · simp
  · intro j hj
    have h : i.val ≠ j.val := fun he => hj (Fin.ext he.symm)
    simp [h]

private theorem complement (X Y : Matrix (Fin (n+1)) (Fin (n+1)) E) :
    let Z := oppositeUnitShift (n+1) E
    let P := strictUpperProjection F E (n+1)
    Matrix.trace (Z * (P X * Y - Y * P X)) =
      Matrix.trace (Z * (X * (Y - P Y) - (Y - P Y) * X)) := by
  intro Z P
  rw [trace, trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.sub_apply, Matrix.mul_apply, P, strictUpperProjection,
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    have h : k < i.succ ↔ ¬ i.castSucc < k := by
      change k.val < i.val + 1 ↔ ¬ i.val < k.val
      omega
    by_cases hk : i.castSucc < k <;> simp [h, hk]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have h : k < i.succ ↔ ¬ i.castSucc < k := by
      change k.val < i.val + 1 ↔ ¬ i.val < k.val
      omega
    by_cases hk : i.castSucc < k <;> simp [h, hk]

end SignedShift

open SignedShift in
theorem signedShift : SignedShiftStatement := by
  intro F E _ _ _ σ n Z P S
  refine ⟨skew σ _, index _, trace, ?_, ?_, ?_, ?_, complement (F := F)⟩
  · intro X
    ext i j
    by_cases h : i < j <;> simp [P, strictUpperProjection, h]
  · intro X
    ext i j
    change signedAdjoint σ _ (P X) i j = if i < j then signedAdjoint σ _ X i j else 0
    rw [signedAdjoint_entry, signedAdjoint_entry]
    by_cases h : i < j <;> simp [P, strictUpperProjection, Fin.rev_lt_rev, h]
  · intro X h
    obtain ⟨a, ha⟩ := commute_poly (shift (E := E) (n+1)) X h.symm
    ext i j
    change (if i < j then X i j else 0) = 0
    split
    · rename_i hij
      rw [ha, Matrix.sum_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hz : (oppositeUnitShift (n+1) E ^ k.val) i j = 0 := by
        by_contra hn
        have := (power (shift (E := E) _) _ _ _).mp hn
        omega
      rw [Matrix.smul_apply, hz, smul_zero]
    · rfl
  · intro X h
    rw [trace]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi := congrArg (fun A : Matrix (Fin (n+1)) (Fin (n+1)) E => A i.castSucc i.succ) h
    simpa [P, strictUpperProjection, Fin.castSucc_lt_succ] using hi

end Langlands.Endoscopy.Generic
