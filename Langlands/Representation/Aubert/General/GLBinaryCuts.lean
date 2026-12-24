import Langlands.Representation.Aubert.General.GLBinaryRefinement
import Langlands.Representation.Aubert.General.GLAmbientCuts
import Langlands.Representation.Aubert.General.RationalFaceRoots
import Langlands.Representation.Aubert.TerminalTensor
import Langlands.GroupScheme.Rational.GeneralLinearProof
import Langlands.GroupScheme.Reductive.GeneralLinear

/-! # Simple roots and cuts in the standard two-block Levi -/

noncomputable section
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency.types false
universe u v
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RationalPointFamily.GL
open GroupScheme Langlands.GeneralLinear Shahidi CutComplex

variable (k : Type u) [Field k]
variable {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
local notation "C" => twoBlocks a b ha hb

section Positions
variable {X : Type u} {Y : Type v} (e : Fin (a+b-1) ≃ Y)
    (f : X ≃ ↥((twoBlocks a b ha hb).uncuts.map e.toEmbedding))

private def position (x : X) : Fin (a+b-1) := e.symm (f x).val

private theorem position_injective : Function.Injective (position ha hb e f) :=
  e.symm.injective.comp (Subtype.val_injective.comp f.injective)

private abbrev positionOrder := LinearOrder.lift' (position ha hb e f) (position_injective ha hb e f)

private def atEdge (i : Fin (a+b-1)) (h : i ∈ (C).uncuts) : X :=
  f.symm ⟨e i, Finset.mem_map.mpr ⟨i, h, rfl⟩⟩

private theorem position_atEdge (i : Fin (a+b-1)) (h : i ∈ (C).uncuts) :
    position ha hb e f (atEdge ha hb e f i h) = i := by
  simp only [position, atEdge, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

private def splitPositions : letI := positionOrder ha hb e f
    SplitOrder (Fin (a-1)) (Fin (b-1)) X := by
  letI := positionOrder ha hb e f
  let l := fun i => atEdge ha hb e f (leftEdge b i) (leftEdge_uncut ha hb i)
  let r := fun j => atEdge ha hb e f (rightEdge a j) (rightEdge_uncut ha hb j)
  have hl : StrictMono l := by
    intro i i' h
    change position ha hb e f (l i) < position ha hb e f (l i')
    simp only [l, position_atEdge]
    exact h
  have hr : StrictMono r := by
    intro j j' h
    change position ha hb e f (r j) < position ha hb e f (r j')
    simp only [r, position_atEdge]
    exact Nat.add_lt_add_left h a
  refine ⟨OrderEmbedding.ofStrictMono l hl, OrderEmbedding.ofStrictMono r hr, ?_, ?_⟩
  · intro i j
    change position ha hb e f (l i) < position ha hb e f (r j)
    simp only [l, r, position_atEdge]
    change i.val < a + j.val
    omega
  · intro x
    have h : position ha hb e f x ∈ (C).uncuts := by
      obtain ⟨i, hi, he⟩ := Finset.mem_map.mp (f x).property
      change e i = (f x).val at he
      rwa [position, ← he, Equiv.symm_apply_apply]
    rcases edge_cases ha hb _ h with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact .inl ⟨i, position_injective ha hb e f
        ((position_atEdge ha hb e f _ (leftEdge_uncut ha hb i)).trans hi)⟩
    · exact .inr ⟨j, position_injective ha hb e f
        ((position_atEdge ha hb e f _ (rightEdge_uncut ha hb j)).trans hj)⟩

private theorem positions_complement [Fintype X]
    (s : Finset (Fin (a-1))) (t : Finset (Fin (b-1))) : letI := positionOrder ha hb e f
    leviIndex ((C).uncuts.map e.toEmbedding)
        ((Finset.univ \ (splitPositions ha hb e f).join s t).map f.toEmbedding) =
      ((C).flatten (binaryRefinement ha hb s t)).uncuts.map e.toEmbedding := by
  let := positionOrder ha hb e f
  let E := splitPositions ha hb e f
  let D := (C).flatten (binaryRefinement ha hb s t)
  have h (x : X) : (f x).val ∈ D.uncuts.map e.toEmbedding ↔ x ∉ E.join s t := by
    rcases E.cover x with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · rw [E.mem_l]
      change (f (atEdge ha hb e f (leftEdge b i) (leftEdge_uncut ha hb i))).val ∈ _ ↔ _
      rw [atEdge, Equiv.apply_symm_apply]
      change e.toEmbedding (leftEdge b i) ∈ D.uncuts.map e.toEmbedding ↔ _
      rw [Finset.mem_map', leftEdge_flatten]
    · rw [E.mem_r]
      change (f (atEdge ha hb e f (rightEdge a j) (rightEdge_uncut ha hb j))).val ∈ _ ↔ _
      rw [atEdge, Equiv.apply_symm_apply]
      change e.toEmbedding (rightEdge a j) ∈ D.uncuts.map e.toEmbedding ↔ _
      rw [Finset.mem_map', rightEdge_flatten]
  apply Finset.Subset.antisymm
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hz
    exact (h x).mpr (Finset.mem_sdiff.mp hx).2
  · intro y hy
    have hy' : y ∈ (C).uncuts.map e.toEmbedding := by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hy
      refine Finset.mem_map.mpr ⟨i, ?_, rfl⟩
      rw [BlockShape.mem_uncuts_iff] at hi ⊢
      exact fun hcut => hi (cuts_subset_flatten C _ hcut)
    obtain ⟨x, hx⟩ := f.surjective ⟨y, hy'⟩
    have he : (f x).val = y := congrArg Subtype.val hx
    refine Finset.mem_map.mpr ⟨f x, Finset.mem_map.mpr ⟨x, ?_, rfl⟩, he⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (h x).mp (he.symm ▸ hy)⟩
end Positions

local notation "diagT" => GroupScheme.GeneralLinear.diagonalTorus (Fin (a+b)) (CommRingCat.of k)
local notation "ν" => upperCocharacter k (a+b)
local notation "hν" => upperCocharacter_strictAnti k (a+b)
local notation "edge" => edgeSimpleRootEquiv k ν hν
local notation "hG" => isConnectedReductive_generalLinear k (Fin (a+b))
local notation "hi" => GroupScheme.GeneralLinear.isMaximalSplitTorus_diagonalTorus (n := Fin (a+b)) k
local notation "gen" => upperCocharacter_generic k (a+b)

/-- The ambient roots of the standard two-block Levi. -/
abbrev binaryRoots := blockRootSubsetEquiv k ν hν C

local notation "K" => binaryRoots k ha hb
local notation "levT" => Standard.leviTorusHom diagT ν (rootSet diagT ν K)
local notation "ε" => faceLeviRootEquiv diagT ν hG hi gen K

local instance binaryAffine : IsAffineHom (Standard.leviScheme diagT ν (rootSet diagT ν K)).X.hom :=
  (aubertLeviScheme_isConnectedReductive hG diagT ν hi gen K).isAffineHom

/-- Order the intrinsic simple roots by their positions in the ambient group. -/
abbrev binaryOrder : LinearOrder (SimpleRoot levT ν) := positionOrder ha hb edge ε

/-- Split the intrinsic Levi order into the two consecutive orders of edges. -/
def binaryEdges : letI := binaryOrder k ha hb
    SplitOrder (Fin (a-1)) (Fin (b-1)) (SimpleRoot levT ν) := splitPositions ha hb edge ε

/-- After removing cuts in each of the two blocks, the remaining roots,
viewed in the ambient group, are those of the flattened shape. -/
theorem binary_complement [Fintype (SimpleRoot levT ν)]
    (s : Finset (Fin (a-1))) (t : Finset (Fin (b-1))) : letI := binaryOrder k ha hb
    leviIndex K ((Finset.univ \ (binaryEdges k ha hb).join s t).map (ε).toEmbedding) =
      blockRootSubsetEquiv k ν hν ((C).flatten (binaryRefinement ha hb s t)) :=
  positions_complement ha hb edge ε s t

end Langlands.Aubert.General.RationalPointFamily.GL
