import Langlands.Representation.Aubert.General.GLBinaryCuts
import Langlands.Representation.Aubert.General.GroupTransport

/-! # Matrix coordinates on the rational points of a two-block Levi -/

noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RationalPointFamily.GL
open GroupScheme Langlands.AlgebraicGeometry.PointTopology Shahidi ActualCutComplex

variable (k : Type u) [Field k] [TopologicalSpace k] [IsTopologicalRing k]
variable {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
local notation "C" => twoBlocks a b ha hb
local notation "diagT" => GroupScheme.GeneralLinear.diagonalTorus (Fin (a+b)) (CommRingCat.of k)
local notation "ν" => upperCocharacter k (a+b)
local notation "hν" => upperCocharacter_strictAnti k (a+b)
local notation "hG" => isConnectedReductive_generalLinear k (Fin (a+b))
local notation "hi" => GroupScheme.GeneralLinear.isMaximalSplitTorus_diagonalTorus (n := Fin (a+b)) k
local notation "gen" => upperCocharacter_generic k (a+b)
local notation "K" => binaryRoots k ha hb
local notation "levT" => Standard.leviTorusHom diagT ν (rootSet diagT ν K)
local notation "levG" => Standard.leviScheme diagT ν (rootSet diagT ν K)
local notation "θ" => GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv (a+b) k

local instance binaryPointAffineHom : IsAffineHom (levG).X.hom :=
  (aubertLeviScheme_isConnectedReductive hG diagT ν hi gen K).isAffineHom
local instance binaryPointAffine : IsAffine (levG).X.left := isAffine_of_isAffineHom (levG).X.hom
local instance binaryPointTopology : TopologicalSpace (RationalPoint k (levG).X) := pointTopology

/-- The standard rational Levi subgroup in matrix block coordinates. -/
def binaryLeviBlocks : levi diagT ν K ≃ₜ* (C).Levi k :=
  (GroupTransport.subgroupEquiv θ
    (fun x => SetLike.ext_iff.mp (levi_blockRootSubsetEquiv k ν hν C) x)).trans
      ((C).leviEquivContinuous k).symm

/-- Rational points of the standard Levi scheme as a product of two matrix groups. -/
def binaryPoints : RationalPoint k (levG).X ≃ₜ*
    (Langlands.GeneralLinear a k × Langlands.GeneralLinear b k) :=
  ((leviRationalPointHomeomorph diagT ν K).trans (binaryLeviBlocks k ha hb)).trans
    (twoBlockLeviContinuousEquiv ha hb k)

theorem binaryLeviBlocks_embedding (x : levi diagT ν K) :
    (C).leviEmbedding k (binaryLeviBlocks k ha hb x) = θ x.val := by
  let y : (C).leviSubgroup k := ⟨θ x.val,
    (SetLike.ext_iff.mp (levi_blockRootSubsetEquiv k ν hν C) x.val).mp x.property⟩
  exact congrArg Subtype.val (((C).leviEquivContinuous k).apply_symm_apply y)

/-- For a joined cut set, the intrinsic parabolic and radical of the Levi
scheme correspond to the products of the two matrix subgroups. -/
theorem binary_mem [Fintype (SimpleRoot levT ν)]
    (s : Finset (Fin (a-1))) (t : Finset (Fin (b-1))) (z : RationalPoint k (levG).X) :
    letI := binaryOrder k ha hb
    let I := Finset.univ \ (binaryEdges k ha hb).join s t
    (z ∈ parabolic levT ν I ↔ binaryPoints k ha hb z ∈
        ((shape s).parabolic k).prod ((shape t).parabolic k)) ∧
      (z ∈ unipotent levT ν I ↔ binaryPoints k ha hb z ∈
        ((shape s).unipotentSubgroup k).prod ((shape t).unipotentSubgroup k)) := by
  let := binaryOrder k ha hb
  let I := Finset.univ \ (binaryEdges k ha hb).join s t
  have h := faceLevi_mem diagT ν hG hi gen K I z
  dsimp only [I] at h
  rw [binary_complement, parabolic_blockRootSubsetEquiv, unipotent_blockRootSubsetEquiv] at h
  let x := leviRationalPointHomeomorph diagT ν K z
  have hm := binaryRefinement_mem ha hb s t k (binaryLeviBlocks k ha hb x)
  rw [binaryLeviBlocks_embedding] at hm
  exact ⟨h.1.trans hm.1, h.2.trans hm.2⟩

end Langlands.Aubert.General.RationalPointFamily.GL
