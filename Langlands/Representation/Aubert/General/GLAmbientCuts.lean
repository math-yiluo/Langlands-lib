import Langlands.Representation.Aubert.General.GeneralLinearRationalIndexing
import Langlands.Group.GL.AlgebraicPointTopology
import Langlands.Representation.Aubert.ActualCutComplex

/-! # Ordering the simple roots for the matrix cut complex -/

noncomputable section
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RationalPointFamily.GL
open GroupScheme Langlands.AlgebraicGeometry.PointTopology ActualCutComplex

variable (k : Type u) [Field k] (n : ℕ)
local notation "diagT" => GroupScheme.GeneralLinear.diagonalTorus (Fin n) (CommRingCat.of k)
local notation "ν" => upperCocharacter k n
local notation "edge" => edgeSimpleRootEquiv k ν (upperCocharacter_strictAnti k n)

/-- Order the simple roots of the upper chamber by the adjacent matrix edges. -/
abbrev ambientOrder : LinearOrder (SimpleRoot diagT ν) :=
  LinearOrder.lift' (edge).symm (edge).symm.injective

/-- The increasing identification of cuts and simple roots. -/
def ambientEdges : letI := ambientOrder k n
    Fin (n-1) ≃o SimpleRoot diagT ν :=
  letI := ambientOrder k n
  { toEquiv := edge
    map_rel_iff' := by
      intro x y
      change (edge).symm (edge x) ≤ (edge).symm (edge y) ↔ x ≤ y
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] }

/-- Removing the roots at the specified cuts retains precisely the roots
inside the resulting blocks. -/
theorem ambient_complement [Fintype (SimpleRoot diagT ν)]
    (s : Finset (Fin (n-1))) : letI := ambientOrder k n
    Finset.univ \ s.map (ambientEdges k n).toEquiv.toEmbedding =
      blockRootSubsetEquiv k ν (upperCocharacter_strictAnti k n) (shape s) := by
  let := ambientOrder k n
  change Finset.univ \ s.map (edge).toEmbedding = (shape s).uncuts.map (edge).toEmbedding
  ext x
  obtain ⟨i, rfl⟩ := (edge).surjective x
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
  change (edge).toEmbedding i ∉ s.map (edge).toEmbedding ↔
    (edge).toEmbedding i ∈ (shape s).uncuts.map (edge).toEmbedding
  simp only [Finset.mem_map', Langlands.GeneralLinear.BlockShape.mem_uncuts_iff,
    shape, Langlands.GeneralLinear.BlockShape.cuts_cutEquiv_symm]

variable [TopologicalSpace k] [IsTopologicalRing k]

/-- In the canonical matrix chart, the rational subgroups at a removed set
of roots are the parabolic and radical of the corresponding cut shape. -/
theorem ambient_mem [Fintype (SimpleRoot diagT ν)] (s : Finset (Fin (n-1)))
    (z : RationalPoint k (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of k)).X) :
    letI := ambientOrder k n
    let I := Finset.univ \ s.map (ambientEdges k n).toEquiv.toEmbedding
    let θ := GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv n k
    (z ∈ parabolic diagT ν I ↔ θ z ∈ (shape s).parabolic k) ∧
      (z ∈ unipotent diagT ν I ↔ θ z ∈ (shape s).unipotentSubgroup k) := by
  let := ambientOrder k n
  dsimp only
  rw [ambient_complement, parabolic_blockRootSubsetEquiv, unipotent_blockRootSubsetEquiv]
  exact ⟨Iff.rfl, Iff.rfl⟩

end Langlands.Aubert.General.RationalPointFamily.GL
