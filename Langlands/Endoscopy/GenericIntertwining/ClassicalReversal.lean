import Langlands.Endoscopy.GenericIntertwining.SplitBCGeneration
import Langlands.Endoscopy.Classical.SplitBCIwasawaProof
import Langlands.Endoscopy.Classical.SplitBCTorusProof
import Langlands.Endoscopy.Classical.EvenOrthogonalStandardFlags
import Langlands.Representation.Aubert.General.RestrictedLeviTopology
import Langlands.Representation.NormalizedIntertwining.UnnormalizedGroupData

/-! # Generation by compact subgroups via the long representative -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.ArthurNormalization

open SelfDualBlocks SplitBC Aubert.General NormalizedIntertwining.Unnormalized
open EvenOrthogonal.MatrixModel (allCuts)
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.SplitBC.PadicPoints

namespace compactSpan

variable {R : Type*} [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
  {K : Subgroup R}

/-- If the square is in a compact subgroup, the entire cyclic group has compact closure. -/
theorem of_square (hk : IsCompact (K : Set R)) {x : R} (hx : x * x ∈ K) :
    x ∈ compactSpan R := by
  apply mem (K := (Subgroup.zpowers x).topologicalClosure) _
    (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers x))
  apply (hk.union (hk.image (continuous_id.mul continuous_const :
    Continuous (fun y : R => y * x)))).closure_of_subset
  rintro _ ⟨m, rfl⟩
  have h (j : ℤ) : x ^ (2 * j) ∈ K := by
    rw [zpow_mul, show (2 : ℤ) = ↑(2 : ℕ) by rfl, zpow_natCast, sq]
    exact K.zpow_mem hx j
  obtain ⟨j, rfl | rfl⟩ := Int.even_or_odd' m
  · exact Or.inl (h j)
  · simp only [zpow_add, zpow_one]
    exact Or.inr ⟨_, h j, rfl⟩

theorem of_reversal (hk : IsCompact (K : Set R)) {w t : R} (hw : w ∈ K)
    (ht : t * w * t ∈ K) : t ∈ compactSpan R := by
  have h : t * w ∈ compactSpan R := of_square hk (by rw [← mul_assoc]; exact K.mul_mem ht hw)
  simpa only [mul_inv_cancel_right] using (compactSpan R).mul_mem h
    ((compactSpan R).inv_mem (mem hk hw))

end compactSpan

section Matrix
variable {b : Family} {n : ℕ} {k : Type*} [Field k]

theorem strictMono_allCuts : StrictMono (cutLabel b (allCuts n)) := by
  intro i j hij
  have h : i.val < j.val := hij
  by_cases hi : i.val < n
  · exact LeviBlocks.cutLabel_lt_of_end (allCuts n) (k := i.val + 1)
      (Finset.mem_Icc.mpr ⟨by omega, hi⟩) h (Nat.lt_succ_self _)
  · have hs : size b n ≤ 2 * n + 1 := by cases b <;> simp [size]
    have hj : j.rev.val < n := by rw [Fin.val_rev]; omega
    have hr : cutLabel b (allCuts n) j.rev < cutLabel b (allCuts n) i.rev :=
      LeviBlocks.cutLabel_lt_of_end (allCuts n) (k := j.rev.val + 1)
        (Finset.mem_Icc.mpr ⟨by omega, hj⟩) (by rw [Fin.val_rev, Fin.val_rev]; omega)
        (Nat.lt_succ_self _)
    rw [cutLabel_isSelfDual _ j, cutLabel_isSelfDual _ i, neg_lt_neg_iff] at hr
    exact hr

theorem diagonal_allCuts {t : Mat b n k} (ht : IsBlockDiagonal (cutLabel b (allCuts n)) t) :
    t = Matrix.diagonal (Matrix.diag t) := by
  ext i j
  by_cases h : i = j
  · simp [h]
  · rw [Matrix.diagonal_apply_ne _ h, ht i j (strictMono_allCuts.injective.ne h)]

/-- Products of the opposite diagonal entries, in the coordinate order of the form. -/
def pairedDiagonal (t : Mat b n k) : Mat b n k :=
  Matrix.diagonal fun i => t i i * t i.rev i.rev

theorem pairedDiagonal_mul {t w : Mat b n k}
    (ht : IsBlockDiagonal (cutLabel b (allCuts n)) t)
    (hw : IsAntidiagonal (cutLabel b (allCuts n)) w) :
    t * w * t = pairedDiagonal t * w := by
  ext i j
  unfold pairedDiagonal
  rw [Matrix.diagonal_mul, diagonal_allCuts ht, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
  by_cases h : w i j = 0
  · simp [h]
  · have e : j = i.rev := strictMono_allCuts.injective
      ((hw i j h).trans (cutLabel_isSelfDual (allCuts n) i).symm)
    rw [e, mul_right_comm]

end Matrix

open private SplitBC.diagonal_points_iff from Langlands.Endoscopy.Classical.SplitBCTorusProof

universe u
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (b : Family) (n : ℕ)

theorem compactSpan.splitBC : compactSpan (points b n F.Carrier) = ⊤ := by
  let c := allCuts n
  have hi := iwasawaStatement F b n c
  refine compactSpan.iwasawa (standardParabolic (b := b) F c) hi.compact hi.iwasawa ?_ ?_
  · exact isLimitOfCompactSubgroups_subgroupOf _ _ (isClosed_points F b n)
      (unipotentSubgroup_isLimitOfCompactSubgroups F (shape (cutLabel b c)))
  intro t ht
  let w := (jacquetCell (b := b) F c).long
  have hd := LeviBlocks.isBlockDiagonal_of_mem (b := b) (F := F.Carrier) c ⟨t, ht⟩
  have hp := ((SplitBC.diagonal_points_iff (g := t.val) (diagonal_allCuts hd)).mp t.property).1
  have e : pairedDiagonal t.val.val = 1 := by
    change Matrix.diagonal (fun i => t.val.val i i * t.val.val i.rev i.rev) = 1
    exact (congrArg Matrix.diagonal (funext hp)).trans Matrix.diagonal_one
  have htw : t * w * t = w := by
    apply Subtype.ext
    apply Units.ext
    change t.val.val * w.val.val * t.val.val = w.val.val
    rw [pairedDiagonal_mul (t := t.val.val) (w := w.val.val) hd (long_isReversing c).1,
      e, one_mul]
  exact compactSpan.of_reversal hi.compact hi.long_mem (by rw [htw]; exact hi.long_mem)

open ClassicalTits LocalFactor.PadicAbelian

theorem TorusGeneration.splitBC {n : ℕ} (c : EvenOrthogonal.Cuts n) (π : F.Carrierˣ)
    (hp : 0 < F.canonicalTopologicalData.ord π) :
    TorusGeneration (BC.frame F b n) (BC.level b c) (standardParabolic (b := b) F c).M π :=
  splitBC_of_residual F b c π hp (compactSpan.splitBC F b _)

theorem TorusGeneration.splitBC_uniformizer {n : ℕ} (c : EvenOrthogonal.Cuts n) :
    TorusGeneration (BC.frame F b n) (BC.level b c) (standardParabolic (b := b) F c).M
      (uniformizerUnit F.canonicalTopologicalData) := by
  apply splitBC
  rw [uniformizerUnit_ord]
  exact zero_lt_one

end Langlands.Endoscopy.GenericIntertwining.ArthurNormalization
