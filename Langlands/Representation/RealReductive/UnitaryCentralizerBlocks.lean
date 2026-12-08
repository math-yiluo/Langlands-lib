import Langlands.Shimura.Unitary.ComplexMatrixInvolution
import Langlands.Shimura.Unitary.SignatureSimilitudeDeformation
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Topology.Instances.Matrix

/-!
# Matrix blocks of a diagonal unitary centralizer

Group the coordinates of a diagonal matrix by their eigenvalues. Ordering the indices
within each fiber puts the restricted signature in its standard diagonal form.
-/

open Matrix Langlands.Shimura
open scoped Classical

namespace Langlands.RealReductive

noncomputable section

variable {n : ℕ} (a : Fin n → ℂ)

/-- The finite type of distinct entries of the diagonal. -/
abbrev UnitaryCluster := (Finset.univ.image a : Finset ℂ)

/-- The cluster containing an index. -/
def unitaryClusterLabel (k : Fin n) : UnitaryCluster a :=
  ⟨a k, Finset.mem_image_of_mem a (Finset.mem_univ k)⟩

/-- The coordinates of one cluster, with their inherited order. -/
abbrev UnitaryClusterFiber (c : UnitaryCluster a) := {k : Fin n // unitaryClusterLabel a k = c}

/-- The size of an eigenvalue block. -/
abbrev unitaryClusterSize (c : UnitaryCluster a) := Fintype.card (UnitaryClusterFiber a c)

/-- The increasing enumeration of a cluster. -/
def unitaryClusterOrderIso (c : UnitaryCluster a) :
    Fin (unitaryClusterSize a c) ≃o UnitaryClusterFiber a c :=
  Fintype.orderIsoFinOfCardEq _ rfl

/-- The original index of a coordinate of a block. -/
def unitaryClusterCoordinates : (Σ c : UnitaryCluster a, Fin (unitaryClusterSize a c)) ≃ Fin n :=
  (Equiv.sigmaCongrRight fun c => (unitaryClusterOrderIso a c).toEquiv).trans
    (Equiv.sigmaFiberEquiv (unitaryClusterLabel a))

@[simp] theorem unitaryClusterLabel_coordinates (c : UnitaryCluster a)
    (j : Fin (unitaryClusterSize a c)) :
    unitaryClusterLabel a (unitaryClusterCoordinates a ⟨c, j⟩) = c :=
  (unitaryClusterOrderIso a c j).property

theorem apply_unitaryClusterCoordinates (c : UnitaryCluster a)
    (j : Fin (unitaryClusterSize a c)) : a (unitaryClusterCoordinates a ⟨c, j⟩) = c.val :=
  congrArg Subtype.val (unitaryClusterLabel_coordinates a c j)

/-- The number of positive coordinates of a cluster for signature `p`. -/
def unitaryClusterSignature (p : ℕ) (c : UnitaryCluster a) : ℕ :=
  (Finset.univ.filter fun j : Fin (unitaryClusterSize a c) =>
    (unitaryClusterCoordinates a ⟨c, j⟩).val < p).card

/-- Increasing enumeration keeps the positive coordinates at the beginning of each block. -/
theorem unitaryClusterCoordinates_lt_signature (p : ℕ) (c : UnitaryCluster a)
    (j : Fin (unitaryClusterSize a c)) :
    (unitaryClusterCoordinates a ⟨c, j⟩).val < p ↔ j.val < unitaryClusterSignature a p c := by
  let m := unitaryClusterSize a c
  let s : Finset (Fin m) := Finset.univ.filter fun k =>
    (unitaryClusterCoordinates a ⟨c, k⟩).val < p
  have hmem (k : Fin m) : k ∈ s ↔ (unitaryClusterCoordinates a ⟨c, k⟩).val < p := by simp [s]
  have hmono : Monotone (fun k : Fin m => (unitaryClusterCoordinates a ⟨c, k⟩).val) :=
    fun _ _ h => (unitaryClusterOrderIso a c).monotone h
  change _ ↔ j.val < s.card
  rw [← hmem j]
  let t := Finset.univ \ s
  by_cases ht : t.Nonempty
  · let b := t.min' ht
    have hb : b ∉ s := (Finset.mem_sdiff.mp (Finset.min'_mem t ht)).2
    have hs : s = Finset.Iio b := by
      ext k
      rw [Finset.mem_Iio]
      constructor
      · intro hk
        by_contra! hbk
        exact hb ((hmem b).mpr (lt_of_le_of_lt (hmono hbk) ((hmem k).mp hk)))
      · intro hk
        by_contra hks
        exact (not_lt_of_ge (Finset.min'_le t k (Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ k, hks⟩))) hk
    rw [hs, Finset.mem_Iio, Fin.card_Iio]
    rfl
  · have hs : s = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro k
      by_contra hk
      exact ht ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩⟩
    rw [hs, Finset.card_univ, Fintype.card_fin]
    exact iff_of_true (Finset.mem_univ _) j.isLt

/-- Families of square complex matrices indexed by the clusters. -/
abbrev UnitaryBlockMatrices :=
  ∀ c : UnitaryCluster a, Matrix (Fin (unitaryClusterSize a c)) (Fin (unitaryClusterSize a c)) ℂ

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- Embed a family as a block diagonal matrix in the original coordinates. -/
def unitaryBlockEmbedding : UnitaryBlockMatrices a →+* Mat :=
  (Matrix.reindexAlgEquiv ℂ ℂ (unitaryClusterCoordinates a)).toRingHom.comp
    (Matrix.blockDiagonal'RingHom (fun c => Fin (unitaryClusterSize a c)) ℂ)

theorem unitaryBlockEmbedding_apply (X : UnitaryBlockMatrices a) :
    unitaryBlockEmbedding a X =
      Matrix.reindex (unitaryClusterCoordinates a) (unitaryClusterCoordinates a)
        (Matrix.blockDiagonal' X) := rfl

@[simp] theorem unitaryBlockEmbedding_same (X : UnitaryBlockMatrices a) (c : UnitaryCluster a)
    (j k : Fin (unitaryClusterSize a c)) :
    unitaryBlockEmbedding a X (unitaryClusterCoordinates a ⟨c, j⟩)
      (unitaryClusterCoordinates a ⟨c, k⟩) = X c j k := by
  simp [unitaryBlockEmbedding_apply, Matrix.reindex_apply, Matrix.blockDiagonal'_apply_eq]

theorem unitaryBlockEmbedding_different (X : UnitaryBlockMatrices a) {c d : UnitaryCluster a}
    (h : c ≠ d) (j : Fin (unitaryClusterSize a c)) (k : Fin (unitaryClusterSize a d)) :
    unitaryBlockEmbedding a X (unitaryClusterCoordinates a ⟨c, j⟩)
      (unitaryClusterCoordinates a ⟨d, k⟩) = 0 := by
  simp [unitaryBlockEmbedding_apply, Matrix.reindex_apply, Matrix.blockDiagonal'_apply_ne X j k h]

/-- Restrict a matrix to each cluster of indices. -/
def unitaryMatrixBlocks (X : Mat) : UnitaryBlockMatrices a :=
  fun c j k => X (unitaryClusterCoordinates a ⟨c, j⟩) (unitaryClusterCoordinates a ⟨c, k⟩)

@[simp] theorem unitaryMatrixBlocks_embedding (X : UnitaryBlockMatrices a) :
    unitaryMatrixBlocks a (unitaryBlockEmbedding a X) = X := by
  funext c j k
  exact unitaryBlockEmbedding_same a X c j k

theorem unitaryBlockEmbedding_injective : Function.Injective (unitaryBlockEmbedding a) :=
  (show Function.LeftInverse (unitaryMatrixBlocks a) (unitaryBlockEmbedding a)
    from unitaryMatrixBlocks_embedding a).injective

theorem unitaryBlockEmbedding_commutes (X : UnitaryBlockMatrices a) :
    Commute (unitaryBlockEmbedding a X) (Matrix.diagonal a) := by
  apply mul_diagonal_eq_diagonal_mul_iff.mpr
  rintro i j hij
  obtain ⟨⟨c, k⟩, rfl⟩ := (unitaryClusterCoordinates a).surjective i
  obtain ⟨⟨d, l⟩, rfl⟩ := (unitaryClusterCoordinates a).surjective j
  simp only [apply_unitaryClusterCoordinates] at hij
  exact unitaryBlockEmbedding_different a X (fun h => hij (congrArg Subtype.val h)) k l

/-- A commuting matrix can be reconstructed from its diagonal blocks. -/
theorem unitaryBlockEmbedding_matrixBlocks {X : Mat} (h : Commute X (Matrix.diagonal a)) :
    unitaryBlockEmbedding a (unitaryMatrixBlocks a X) = X := by
  have hz := mul_diagonal_eq_diagonal_mul_iff.mp h.eq
  ext i j
  obtain ⟨⟨c, k⟩, rfl⟩ := (unitaryClusterCoordinates a).surjective i
  obtain ⟨⟨d, l⟩, rfl⟩ := (unitaryClusterCoordinates a).surjective j
  by_cases hcd : c = d
  · subst d
    exact unitaryBlockEmbedding_same a (unitaryMatrixBlocks a X) c k l
  · rw [unitaryBlockEmbedding_different a _ hcd]
    symm
    apply hz
    simpa only [apply_unitaryClusterCoordinates] using
      (fun hv => hcd (Subtype.ext hv) : c.val ≠ d.val)

/-- Block embedding intertwines the signature adjoints. -/
theorem signatureAdjoint_unitaryBlockEmbedding (p : ℕ) (X : UnitaryBlockMatrices a) :
    signatureAdjoint n p (unitaryBlockEmbedding a X) =
      unitaryBlockEmbedding a
        (fun c => signatureAdjoint (unitaryClusterSize a c) (unitaryClusterSignature a p c) (X c)) := by
  ext i j
  obtain ⟨⟨c, k⟩, rfl⟩ := (unitaryClusterCoordinates a).surjective i
  obtain ⟨⟨d, l⟩, rfl⟩ := (unitaryClusterCoordinates a).surjective j
  rw [ComplexMatrix.signatureAdjoint_entry]
  by_cases hcd : c = d
  · subst d
    simp only [unitaryBlockEmbedding_same, ComplexMatrix.signatureAdjoint_entry,
      unitaryClusterCoordinates_lt_signature]
  · rw [unitaryBlockEmbedding_different a _ hcd,
      unitaryBlockEmbedding_different a _ (Ne.symm hcd), star_zero, mul_zero, zero_mul]

/-- Matrix trace is the sum of the traces of the blocks. -/
theorem trace_unitaryBlockEmbedding (X : UnitaryBlockMatrices a) :
    Matrix.trace (unitaryBlockEmbedding a X) = ∑ c, Matrix.trace (X c) := by
  rw [unitaryBlockEmbedding_apply, ← Matrix.trace_blockDiagonal']
  exact Fintype.sum_equiv (unitaryClusterCoordinates a).symm _ _ fun _ => rfl

theorem continuous_unitaryBlockEmbedding : Continuous (unitaryBlockEmbedding a) :=
  (continuous_id.matrix_blockDiagonal').matrix_reindex _ _

theorem continuous_unitaryMatrixBlocks : Continuous (unitaryMatrixBlocks a) :=
  continuous_pi fun _ => continuous_matrix fun _ _ => continuous_apply_apply _ _

end

end Langlands.RealReductive
