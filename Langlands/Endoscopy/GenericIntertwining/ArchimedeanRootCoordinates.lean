import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEntryRoots
import Langlands.Endoscopy.Classical.TitsMatrixProof
import Langlands.Endoscopy.Classical.TitsCentralLatticeProof

/-! # The four coroot shapes in split diagonal coordinates -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical

open Langlands.RealReductive ClassicalTits ClassicalWeight
open scoped Matrix Classical

variable {κ : Kind} {n : ℕ} {K : Type*} [RCLike K]

/-- The differential of a classical diagonal cocharacter at the identity,
in the real direction. -/
def splitMatrix (κ : Kind) (K : Type*) [RCLike K] (y : Lattice n) :
    Matrix (Coord κ n) (Coord κ n) K :=
  Matrix.diagonal fun i => algebraMap ℝ K (exponent κ y i : ℝ)

variable [IsModuleTopology ℝ (Matrix (Coord κ n) (Coord κ n) K)]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Coord κ n) (Coord κ n) K) G}
  {S : ParabolicPair R} {L : Levi κ n}

/-- Entries needed to read the positive absolute coroots in the defining representation. -/
structure ClassicalEntries (κ : Kind) (n : ℕ) [IsModuleTopology ℝ
    (Matrix (Coord κ n) (Coord κ n) K)]
    (R : RealReductiveGroup (Matrix (Coord κ n) (Coord κ n) K) G) : Prop where
  diff : ∀ i j : Fin n, i < j → HasEntry R (left κ i) (left κ j)
  sum : κ ≠ .linear → ∀ i j : Fin n, i < j → HasEntry R (left κ i) (left κ j).rev
  short : κ = .odd → ∃ z : Coord κ n, n ≤ z.val ∧ n ≤ z.rev.val ∧
    ∀ i : Fin n, HasEntry R (left κ i) z
  long : κ = .symplectic → ∀ i : Fin n, HasEntry R (left κ i) (left κ i).rev

/-- The integral central cocharacters take values in the split part. -/
def SplitMatrices (L : Levi κ n) (S : ParabolicPair R) : Prop :=
  ∀ y ∈ L.splitCenter, splitMatrix κ K y ∈ S.splitPart

namespace SplitMatrices

variable (h : SplitMatrices L S)

/-- Extend by zero away from the integral split centre. -/
def eval (h : SplitMatrices L S) (y : Lattice n) : S.splitPart :=
  if hy : y ∈ L.splitCenter then ⟨_, h y hy⟩ else 0

theorem coe_eval {y : Lattice n} (hy : y ∈ L.splitCenter) :
    (h.eval y : Matrix (Coord κ n) (Coord κ n) K) = splitMatrix κ K y := by
  rw [eval, dite_eq_left hy]

/-- A short root of type B evaluates at half the coroot value, and a long
root of type C evaluates at twice the coroot value. -/
theorem readsRoots (he : ClassicalEntries κ n R) : ReadsRoots L h.eval := by
  apply ReadsRoots.of_entries
  · intro y hy
    rw [h.coe_eval hy]
    exact Matrix.isDiag_diagonal _
  intro α hα _
  rcases Coroot.positive_iff.mp hα with
    ⟨i, j, hij, rfl⟩ | ⟨hk, i, j, hij, rfl⟩ | ⟨hk, i, rfl⟩ | ⟨hk, i, rfl⟩
  · refine ⟨_, _, he.diff i j hij, 1, one_pos, fun y hy => ?_⟩
    simp [h.coe_eval hy, splitMatrix, exponent_left, sub_dotProduct, axis]
  · refine ⟨_, _, he.sum hk i j hij, 1, one_pos, fun y hy => ?_⟩
    simp [h.coe_eval hy, splitMatrix, exponent_left, exponent_rev_left κ hk,
      add_dotProduct, axis, sub_neg_eq_add]
  · obtain ⟨z, hz, hz', hentry⟩ := he.short hk
    refine ⟨_, _, hentry i, 1 / 2, by norm_num, fun y hy => ?_⟩
    rw [h.coe_eval hy, splitMatrix, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq,
      exponent_left, exponent_middle κ y z (not_lt.mpr hz) (not_lt.mpr hz'), ← map_sub]
    congr 1
    simp [add_dotProduct, axis]
    ring
  · refine ⟨_, _, he.long hk i, 2, by norm_num, fun y hy => ?_⟩
    have hn : κ ≠ .linear := by simp [hk]
    rw [h.coe_eval hy, splitMatrix, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq,
      exponent_left, exponent_rev_left κ hn, ← map_sub]
    congr 1
    simp [axis]
    ring

end SplitMatrices

end Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical
