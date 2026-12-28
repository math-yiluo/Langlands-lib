import Langlands.Endoscopy.GenericIntertwining.ArchimedeanMatrixVolume

/-! # Pinned coordinates in types B and C -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm.MatrixFrame
open Langlands.RealReductive Langlands.Shimura Langlands.LinearLieGroup SmoothModel SelfDualBlocks
open ClassicalTits BC.Transporter
open scoped _root_.Matrix
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {n : ℕ} (K : Type*) [RCLike K] (a : Signed n)

theorem sign_sq (m : ℕ) : ((-1 : K) ^ m) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, neg_sq, one_pow, one_pow]

theorem coeff_sq {k : Kind} (hk : k ≠ .odd) (i : Coord k n) :
    (coeff k K a i) ^ 2 = 1 := by
  have hl (j : Fin n) : (leading k K a j) ^ 2 = 1 := by
    cases k <;> cases a.flip j <;> simp_all [leading, sign_sq]
  rcases coord_cases k i with ⟨j,rfl⟩ | ⟨h,j,rfl⟩ | ⟨h,h'⟩
  · rw [coeff_left, hl]
  · rw [coeff_rev_left _ _ h, mul_pow, inv_pow, hl]
    split <;> simp
  · rw [coeff_middle _ _ _ _ h h', sign_sq]

/-- The scale change on a coordinate axis when the odd orthogonal lift flips it. -/
def wing (i : Coord .odd n) : ℝ := if i.rev.val < n then 2 else 1

theorem wing_pos (i : Coord .odd n) : 0 < wing i := by unfold wing; split <;> norm_num

theorem wing_left (i : Fin n) : wing (left .odd i) = 1 := by
  simp only [wing, rev_left_not_lt .odd (by decide) i, ↓reduceIte]

theorem wing_right (i : Fin n) : wing (left .odd i).rev = 2 := by
  simp only [wing, Fin.rev_rev, left, i.isLt, ↓reduceIte]

/-- The two entries related by the bilinear form carry the same multiplier. -/
def oddWeight (i j : Coord .odd n) : ℝˣ :=
  Units.mk0 (wing i.rev * wing j / 2) (ne_of_gt (div_pos (mul_pos (wing_pos _) (wing_pos _))
    (by norm_num)))

theorem oddWeight_rev (i j : Coord .odd n) : oddWeight j.rev i.rev = oddWeight i j := by
  apply Units.ext
  simp only [oddWeight, Units.val_mk0, Fin.rev_rev, mul_comm]

theorem oddWeight_left (i j : Fin n) : (oddWeight (left .odd i) (left .odd j) : ℝ) = 1 := by
  simp [oddWeight, wing_left, wing_right]

theorem oddWeight_sum (i j : Fin n) : (oddWeight (left .odd i) (left .odd j).rev : ℝ) = 2 := by
  norm_num [oddWeight, wing_right]

theorem oddWeight_neg_sum (i j : Fin n) :
    (oddWeight (left .odd i).rev (left .odd j) : ℝ) = 1 / 2 := by
  norm_num [oddWeight, wing_left]

theorem oddWeight_short (i : Fin n) (j : Coord .odd n) (hj : j.rev = j) :
    (oddWeight (left .odd i) j : ℝ) = 1 ∧ (oddWeight j (left .odd i) : ℝ) = 1 / 2 := by
  have he := congrArg Fin.val hj
  rw [Fin.val_rev] at he
  have hn : ¬j.rev.val < n := by rw [hj]; simp only [Kind.dim] at he; omega
  have hw : wing j = 1 := ite_eq_right hn
  norm_num [oddWeight, wing_left, wing_right, hj, hw]

local notation "φ" => algebraMap ℝ K

theorem wing_row (i : Coord .odd n) :
    (φ (wing (row .odd a i))) ^ 2 = (φ (wing i)) ^ 2 * (coeff .odd K a i) ^ 2 := by
  have h2 : φ 2 = 2 := by rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]
  rcases coord_cases .odd i with ⟨j,rfl⟩ | ⟨h,j,rfl⟩ | ⟨h,h'⟩
  · rw [row_left, coeff_left, leading, mul_pow, sign_sq]
    cases a.flip j <;> norm_num [wing_left, wing_right, h2]
  · rw [row_rev_left _ h, coeff_rev_left _ _ h, mul_pow, inv_pow, leading, mul_pow, sign_sq]
    cases a.flip j <;> norm_num [wing_left, wing_right, h2]
  · rw [row_middle _ _ _ h h', coeff_middle _ _ _ _ h h', sign_sq, mul_one]

theorem wing_rev_row (i : Coord .odd n) :
    (φ (wing (row .odd a i).rev)) ^ 2 * (coeff .odd K a i) ^ 2 = (φ (wing i.rev)) ^ 2 := by
  have hr : (row .odd a i).rev = row .odd a i.rev := (rev_perm .oddSO a i).symm
  have hm : coeff .odd K a i * coeff .odd K a i.rev = 1 := by
    simpa [gramEntry, BC.kind] using paired_coeff K .oddSO a i
  rw [hr, wing_row, mul_assoc, ← mul_pow, mul_comm (coeff .odd K a i.rev), hm, one_pow, mul_one]

theorem odd_balanced : Balanced oddWeight (perm (not_linear .oddSO) a) (scalar K .odd a) := by
  intro i j
  change (φ (wing (row .odd a i).rev * wing (row .odd a j) / 2) * coeff .odd K a i) ^ 2 =
    (φ (wing i.rev * wing j / 2) * coeff .odd K a j) ^ 2
  simp only [map_div₀, map_mul, mul_pow, div_pow, wing_row]
  rw [← wing_rev_row K a i]
  ring

section Symplectic
variable [IsModuleTopology ℝ (SplitBC.Mat .sp n K)]
  (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (SplitBC.Mat .sp n K)).IsPositive)

def symplecticFrame (l : SplitBC.Index .sp n → ℤ) (hl : IsSelfDual l) :
    EntryFrame (bcFlag .sp n K hp l hl).pair (read 1) := by
  refine (of_form _ (bc_scalar K .sp n hp l hl) (bcLie .sp n K hp) ?_
    (Or.inl fun _ => rfl) (d := 1) (fun _ _ => rfl) (fun _ _ => rfl)).frame
  intro i
  change (SplitBC.gramSign .sp n K i.rev : K) = 1 ∨ (SplitBC.gramSign .sp n K i.rev : K) = -1
  unfold SplitBC.gramSign
  split <;> simp

theorem symplectic_moves {c d : EvenOrthogonal.Cuts n}
    (h : (BC.level .sp c).Relative (BC.level .sp d) a) :
    (bcTitsLift K hp h).MovesEntries (read 1) (read 1) := by
  have he : Balanced 1 (perm (not_linear .sp) a) (scalar K .symplectic a) :=
    balanced_of_signs (fun _ _ => rfl) (coeff_sq K a (k := .symplectic) (by decide))
  let : IsModuleTopology ℝ (Matrix (I .sp n) (I .sp n) K) :=
    inferInstanceAs (IsModuleTopology ℝ (SplitBC.Mat .sp n K))
  exact he.moves _ rfl
end Symplectic

section Odd
variable [IsModuleTopology ℝ (SplitBC.Mat .oddSO n K)]
  (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (SplitBC.Mat .oddSO n K)).IsPositive)

def oddFrame (l : SplitBC.Index .oddSO n → ℤ) (hl : IsSelfDual l) :
    EntryFrame (bcFlag .oddSO n K hp l hl).pair (read oddWeight) := by
  let F := bcLie .oddSO n K hp
  have hc : F.c = 1 := by
    funext i
    change SplitBC.gramSign .oddSO n K i.rev = 1
    simp [SplitBC.gramSign]
  have hd := of_form _ (bc_scalar K .oddSO n hp l hl) F (fun i => Or.inl (by rw [hc]; rfl))
    (Or.inl fun _ => rfl) (d := 1) (fun _ _ => rfl) (fun _ _ => rfl)
  exact (hd.exists_weighted (symmetric_stable F hc (fun _ => rfl) oddWeight_rev)).some

theorem odd_moves {c d : EvenOrthogonal.Cuts n}
    (h : (BC.level .oddSO c).Relative (BC.level .oddSO d) a) :
    (bcTitsLift K hp h).MovesEntries (read oddWeight) (read oddWeight) := by
  let : IsModuleTopology ℝ (Matrix (Coord .odd n) (Coord .odd n) K) :=
    inferInstanceAs (IsModuleTopology ℝ (SplitBC.Mat .oddSO n K))
  exact (odd_balanced K a).moves _ rfl
end Odd

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm.MatrixFrame
