import Langlands.Endoscopy.Classical.SplitBCStatement
import Mathlib.LinearAlgebra.Matrix.IsDiag

/-! # The diagonal torus of the split symplectic and odd special orthogonal groups -/

namespace Langlands.Endoscopy.SplitBC

open scoped _root_.Matrix
universe u

variable {b : Family} {n : ℕ} {F : Type u} [Field F]

private theorem diagonal_val (b : Family) (t : Fin n → Fˣ) :
    (diagonal b t).val = Matrix.diagonal (fun i => (weight b i t).val) := rfl

private theorem weight_first (b : Family) (t : Fin n → Fˣ) (i : Fin n) :
    weight b (row b i) t = t i := by
  rw [weight, dite_eq_left (show (row b i).val < n from i.isLt)]
  rfl

private theorem weight_pair (t : Fin n → Fˣ) (i : Index b n) :
    (weight b i t).val * (weight b i.rev t).val = 1 := by
  change (↑(weight b i t * weight b i.rev t) : F) = 1
  have h : ¬(i.val < n ∧ i.rev.val < n) := by
    have hre : i.rev.val = size b n - (i.val + 1) := Fin.val_rev i
    have hn : 2 * n ≤ size b n := by cases b <;> simp [size]
    omega
  by_cases hi : i.val < n
  · have hj : ¬ i.rev.val < n := fun hj => h ⟨hi, hj⟩
    simp only [weight, Fin.rev_rev, hi, hj, ↓reduceDIte]
    simp
  · by_cases hj : i.rev.val < n <;> simp only [weight, Fin.rev_rev, hi, hj, ↓reduceDIte] <;> simp

/-- Only the antidiagonal entries impose equations on a diagonal isometry. -/
private theorem diagonal_isometry_iff (d : Index b n → F) :
    (Matrix.diagonal d)ᵀ * gram b n F * Matrix.diagonal d = gram b n F ↔
      ∀ i, d i * d i.rev = 1 := by
  rw [Matrix.diagonal_transpose]
  constructor
  · intro h i
    have hi := congrArg (fun A : Mat b n F => A i i.rev) h
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, gram, Matrix.of_apply, ite_true] at hi
    split at hi <;> simpa using hi
  · intro h
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_right_comm, gram, Matrix.of_apply]
    by_cases hj : j = i.rev
    · rw [hj, h, one_mul]
    · simp [hj]

private theorem diagonal_points_iff {g : GeneralLinear (size b n) F} {d : Index b n → F}
    (hg : g.val = Matrix.diagonal d) :
    g ∈ points b n F ↔ (∀ i, d i * d i.rev = 1) ∧ (b = .oddSO → ∏ i, d i = 1) := by
  rw [points, Subgroup.mem_inf]
  apply and_congr
  · change g.valᵀ * gram b n F * g.val = gram b n F ↔ _
    rw [hg, diagonal_isometry_iff]
  · by_cases hb : b = .oddSO
    · rw [ite_eq_left hb, MonoidHom.mem_ker, Units.ext_iff]
      change g.val.det = 1 ↔ _
      rw [hg, Matrix.det_diagonal, iff_true_intro hb, true_implies]
    · simp [hb]

/-- Reversal pairs all factors outside the middle into products of one. -/
private theorem prod_eq_middle (d : Index .oddSO n → F) (h : ∀ i, d i * d i.rev = 1)
    (m : Index .oddSO n) (hm : m.val = n) : (∏ i, d i) = d m := by
  have hs : size .oddSO n = 2 * n + 1 := rfl
  have hm' : m.rev = m := by
    apply Fin.ext
    rw [Fin.val_rev, hm]
    omega
  rw [← Finset.mul_prod_erase _ d (Finset.mem_univ m)]
  suffices (∏ i ∈ Finset.univ.erase m, d i) = 1 by rw [this, mul_one]
  refine Finset.prod_involution (fun i _ => i.rev) (fun i _ => h i) ?_ ?_
    (fun i _ => Fin.rev_rev i)
  · intro i hi _ he
    apply (Finset.mem_erase.mp hi).1
    apply Fin.ext
    change i.rev = i at he
    rw [Fin.ext_iff, Fin.val_rev] at he
    omega
  · intro i hi
    exact Finset.mem_erase.mpr ⟨Fin.rev_ne_iff.mpr (by rw [hm']; exact (Finset.mem_erase.mp hi).1),
      Finset.mem_univ _⟩

private theorem diagonal_mem (b : Family) (t : Fin n → Fˣ) :
    diagonal b t ∈ points b n F := by
  refine (diagonal_points_iff (diagonal_val b t)).mpr ⟨weight_pair t, ?_⟩
  intro hb
  subst b
  let m : Index .oddSO n := ⟨n, by simp [size]; omega⟩
  have hm : m.val = n := rfl
  have hr : m.rev.val = n := by
    change 2 * n + 1 - (n + 1) = n
    omega
  rw [prod_eq_middle _ (weight_pair t) m hm]
  simp only [weight, hm, hr, lt_self_iff_false, ↓reduceDIte]
  rfl

/-- The entries on each pair supply both components of a unit. -/
private theorem exists_weights (d : Index b n → F) (h : ∀ i, d i * d i.rev = 1)
    (hdet : b = .oddSO → ∏ i, d i = 1) : ∃ t : Fin n → Fˣ, (fun i => (weight b i t).val) = d := by
  let t : Fin n → Fˣ := fun i =>
    ⟨d (row b i), d (row b i).rev, h _, (mul_comm _ _).trans (h _)⟩
  refine ⟨t, ?_⟩
  funext i
  dsimp only [weight]
  split
  · rfl
  split
  · change d i.rev.rev = d i
    rw [Fin.rev_rev]
  · have hre : i.rev.val = size b n - (i.val + 1) := Fin.val_rev i
    have hb : b = .oddSO := by
      cases b
      · have hs : size .sp n = 2 * n := rfl
        omega
      · rfl
    subst b
    have hs : size .oddSO n = 2 * n + 1 := rfl
    have hi : i.val = n := by omega
    exact (hdet rfl).symm.trans (prod_eq_middle d h i hi)

/-- The image in the classical group consists of precisely its diagonal matrices. -/
theorem torusStatement : TorusStatement.{u} := by
  intro F _ _ b n
  refine ⟨?_, diagonal_mem b, ?_⟩
  · intro s t h
    have hv := congrArg Units.val h
    rw [diagonal_val, diagonal_val] at hv
    funext i
    apply Units.ext
    simpa only [weight_first] using congrFun (Matrix.diagonal_injective hv) (row b i)
  · intro g
    change (∃ t, diagonal b t = g.val) ↔ _
    constructor
    · rintro ⟨t, ht⟩ i j hij
      rw [← ht]
      exact Matrix.diagonal_apply_ne _ hij
    · intro hg
      have hd : g.val.val.IsDiag := fun i j => hg i j
      obtain ⟨hp, hdet⟩ := (diagonal_points_iff hd.diagonal_diag.symm).mp g.property
      obtain ⟨t, ht⟩ := exists_weights _ hp hdet
      refine ⟨t, Units.ext ?_⟩
      rw [diagonal_val, ht, hd.diagonal_diag]

end Langlands.Endoscopy.SplitBC
