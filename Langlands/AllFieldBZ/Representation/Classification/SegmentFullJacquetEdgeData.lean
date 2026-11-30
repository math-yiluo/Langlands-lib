import Langlands.AllFieldBZ.Representation.Classification.SegmentEdgeFactorHypotheses
import Langlands.AllFieldBZ.Representation.Classification.SegmentEdgeJacquetProof
import Langlands.Representation.Classification.SegmentFullJacquetEdges

/-! The actual quotient edge and its equal-block Jacquet filtration. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

namespace Langlands.AllFieldBZ.Classification.SegmentEdge

open CategoryTheory Langlands.GeneralLinear Langlands.Geometric Langlands.CuspidalSupport
open Langlands.SegmentFullJacquet (adjacentSwap)

universe uF uV uW

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)

section Families

variable {m r : ℕ} (hr : 0 < r) (k : ℕ) (hk : k + 1 < (BlockShape.uniform m r hr).length)

/-- Hypothesis (H1) of `SegmentEdgeJacquetFiltration` for a family `Y` on the
blocks of `γ = β.adjacentMerge k hk`: the normalized Jacquet module of `Y j` is
zero along every shape with at least two blocks other than `S j`, where
`S = β.adjacentRefinement k hk`. -/
def FamilyJacquetVanishing
    (Y : letI := T.topology
      ∀ j : Fin ((BlockShape.uniform m r hr).adjacentMerge k hk).length,
        SmoothRep.{0, uF, uW} ℂ
          (GeneralLinear (((BlockShape.uniform m r hr).adjacentMerge k hk).size j) F.Carrier)) :
    Prop :=
  letI := T.topology
  ∀ j (D : BlockShape (((BlockShape.uniform m r hr).adjacentMerge k hk).size j)),
    1 < D.length → D ≠ (BlockShape.uniform m r hr).adjacentRefinement k hk j →
      Subsingleton ((T.normalizedJacquetFunctor D).obj (Y j))

/-- Hypothesis (H2) of `SegmentEdgeJacquetFiltration` for a family `Y` on the
blocks of `γ` and block factors `σ` of `β`: the normalized Jacquet module of
`Y j` along `S j` is equivalent to the external tensor product of the factors
`σ` of the blocks of `β` inside block `j`. -/
def FamilyJacquetEquiv
    (σ : letI := T.topology
      ∀ i : Fin (BlockShape.uniform m r hr).length,
        SmoothRep.{0, uF, uV} ℂ (GeneralLinear ((BlockShape.uniform m r hr).size i) F.Carrier))
    (Y : letI := T.topology
      ∀ j : Fin ((BlockShape.uniform m r hr).adjacentMerge k hk).length,
        SmoothRep.{0, uF, uW} ℂ
          (GeneralLinear (((BlockShape.uniform m r hr).adjacentMerge k hk).size j) F.Carrier)) :
    Prop :=
  letI := T.topology
  ∀ j, Nonempty (((T.normalizedJacquetFunctor
      ((BlockShape.uniform m r hr).adjacentRefinement k hk j)).obj (Y j)).representation.Equiv
    (FiniteTensor.externalSmoothObject (fun t =>
      σ ((BlockShape.uniform m r hr).adjacentBlockEquiv k hk ⟨j, t⟩))).representation)

/-- A slot differs from the merged slot exactly when its index differs from `k`. -/
private theorem ne_adjacentMergeIndex_iff
    (j : Fin ((BlockShape.uniform m r hr).adjacentMerge k hk).length) :
    j ≠ (BlockShape.uniform m r hr).adjacentMergeIndex k hk ↔ j.val ≠ k := by
  rw [Ne, Fin.ext_iff, BlockShape.adjacentMergeIndex_val]

/-- (H1) for the slot products with the merged slot replaced by its quotient by
`W`, from the geometric lemma. -/
theorem updateQuotient_jacquet_subsingleton
    (σ : letI := T.topology
      ∀ i : Fin (BlockShape.uniform m r hr).length,
        SmoothRep.{0, uF, uV} ℂ (GeneralLinear ((BlockShape.uniform m r hr).size i) F.Carrier))
    (hσ : letI := T.topology; ∀ i, (σ i).IsIrreducible ∧ IsSupercuspidal (σ i).representation)
    (W : letI := T.topology
      Subrepresentation (slotFamily T (BlockShape.uniform m r hr) k hk σ
        ((BlockShape.uniform m r hr).adjacentMergeIndex k hk)).representation) :
    letI := T.topology
    FamilyJacquetVanishing T hr k hk
      (Function.update (slotFamily T (BlockShape.uniform m r hr) k hk σ)
        ((BlockShape.uniform m r hr).adjacentMergeIndex k hk)
        (SmoothRep.quotient (slotFamily T (BlockShape.uniform m r hr) k hk σ
          ((BlockShape.uniform m r hr).adjacentMergeIndex k hk)) W)) := by
  let := T.topology
  intro j D hD hne
  by_cases hj : j = (BlockShape.uniform m r hr).adjacentMergeIndex k hk
  · subst hj
    rw [Function.update_self]
    exact slot_subquotient_jacquet_subsingleton T hr k hk σ hσ _ _
      (SmoothRep.IsQuotient.isSubquotient (SmoothRep.quotient_isQuotient W)) D hD hne
  · rw [Function.update_of_ne hj]
    exact slot_subquotient_jacquet_subsingleton T hr k hk σ hσ j _
      (SmoothRep.IsQuotient.isSubquotient ⟨𝟙 _, fun x => ⟨x, rfl⟩⟩) D hD hne

/-- (H2) for the slot products with the merged slot replaced by its quotient by
`W`, against the factors with blocks `k`, `k + 1` exchanged, from Ze80 1.11(b). -/
theorem updateQuotient_jacquet_equiv
    (hjac : AdjacentSupercuspidalProductStructureStatement.{uF, uV} F T)
    (σ : letI := T.topology
      ∀ i : Fin (BlockShape.uniform m r hr).length,
        SmoothRep.{0, uF, uV} ℂ (GeneralLinear ((BlockShape.uniform m r hr).size i) F.Carrier))
    (ρ ρ' : letI := T.topology; SupercuspidalRep.{uF, uV} (F := F.Carrier) (n := r))
    (hρ : letI := T.topology; σ ⟨k, by omega⟩ = ρ.obj)
    (hρ' : letI := T.topology; σ ⟨k + 1, hk⟩ = ρ'.obj)
    (hadj : letI := T.topology
      ρ'.isoClass = T.supercuspidalClassRealPowerTwist r 1 ρ.isoClass ∨
        ρ.isoClass = T.supercuspidalClassRealPowerTwist r 1 ρ'.isoClass)
    (W : letI := T.topology
      Subrepresentation (slotFamily T (BlockShape.uniform m r hr) k hk σ
        ((BlockShape.uniform m r hr).adjacentMergeIndex k hk)).representation)
    (hW₀ : W ≠ ⊥) (hW₁ : W ≠ ⊤) :
    letI := T.topology
    FamilyJacquetEquiv T hr k hk (swappedFactors T hr k hk σ)
      (Function.update (slotFamily T (BlockShape.uniform m r hr) k hk σ)
        ((BlockShape.uniform m r hr).adjacentMergeIndex k hk)
        (SmoothRep.quotient (slotFamily T (BlockShape.uniform m r hr) k hk σ
          ((BlockShape.uniform m r hr).adjacentMergeIndex k hk)) W)) := by
  let := T.topology
  intro j
  by_cases hj : j = (BlockShape.uniform m r hr).adjacentMergeIndex k hk
  · subst hj
    rw [Function.update_self]
    exact merged_quotient_jacquet_equiv T hr k hk hjac σ ρ ρ' hρ hρ' hadj W hW₀ hW₁
  · rw [Function.update_of_ne hj]
    exact slot_jacquet_equiv_swapped_of_ne T hr k hk σ j
      ((ne_adjacentMergeIndex_iff hr k hk j).mp hj)

end Families

/-- Replacing a merged slot by its proper quotient reverses the order of
its two Jacquet factors. The edge Jacquet filtration describes the
normalized Jacquet module of the ambient quotient. -/
def EdgeQuotientData {m r : ℕ} (hr : 0 < r)
    (σ : letI := T.topology
      Fin m → SmoothRep.{0, uF, uV} ℂ (GeneralLinear r F.Carrier)) : Prop :=
  letI := T.topology
      ∀ (k : ℕ) (hk : k + 1 < (BlockShape.uniform m r hr).length),
      ∃ (Y : ∀ j, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear
          (((BlockShape.uniform m r hr).adjacentMerge k hk).size j) F.Carrier))
        (N : ℕ) (e : Fin N ≃ {v : MinimalConjugatingPermutations (F := F.Carrier)
            (BlockShape.uniform m r hr) (BlockShape.uniform m r hr) //
          IsMinimalRepresentative ((BlockShape.uniform m r hr).adjacentMerge k hk)
            (BlockShape.uniform m r hr) v.val.val})
        (s : ObjectRepFiltration (Rep.of ((T.normalizedJacquetFunctor
          (BlockShape.uniform m r hr)).obj ((T.normalizedProductInductionFunctor
            ((BlockShape.uniform m r hr).adjacentMerge k hk)).obj Y)).representation) N),
        (∀ i, Nonempty ((s.gradedRepresentation i).ρ.Equiv
          (transport _ _ (e i).val.val.val (e i).val.property
            (FiniteTensor.externalSmoothObject (fun i =>
              σ (adjacentSwap k hk i))).representation))) ∧
        ∃ q : ((T.normalizedProductInductionFunctor (BlockShape.uniform m r hr)).obj σ).representation.IntertwiningMap
            ((T.normalizedProductInductionFunctor
              ((BlockShape.uniform m r hr).adjacentMerge k hk)).obj Y).representation,
          Function.Surjective q

/-- Every adjacent pair of related supercuspidal factors supplies the actual
quotient edge with the transposed Jacquet tensor. -/
theorem edgeQuotientData {m r : ℕ} (hr : 0 < r)
    (hcomp : AdjacentSupercuspidalProductStructureStatement.{uF, uV} F T)
    (A : letI := T.topology
      Fin m → SupercuspidalRep.{uF, uV} (F := F.Carrier) (n := r))
    (hadj : letI := T.topology
      ∀ (k : ℕ) (hk : k + 1 < m),
        (A ⟨k + 1, hk⟩).isoClass = T.supercuspidalClassRealPowerTwist r 1 (A ⟨k, by omega⟩).isoClass ∨
          (A ⟨k, by omega⟩).isoClass = T.supercuspidalClassRealPowerTwist r 1 (A ⟨k + 1, hk⟩).isoClass) :
    EdgeQuotientData T hr (fun i => (A i).obj) := by
  let := T.topology
  intro k hk
  let B := BlockShape.uniform m r hr
  let j := B.adjacentMergeIndex k hk
  let σ := fun i => (A i).obj
  let L := A ⟨k, by have : k + 1 < m := hk; omega⟩
  let R := A ⟨k + 1, hk⟩
  obtain ⟨W, h0, h1⟩ := exists_merged_proper_subrepresentation T hr k hk hcomp σ L R rfl rfl
    (hadj k hk)
  let P := slotFamily T B k hk σ j
  let Y := Function.update (slotFamily T B k hk σ) j (SmoothRep.quotient P W)
  have hY₀ := updateQuotient_jacquet_subsingleton T hr k hk σ
    (fun i => (A i).property) W
  have hY₁ := updateQuotient_jacquet_equiv T hr k hk hcomp σ L R rfl rfl (hadj k hk) W h0 h1
  obtain ⟨N, e, s, hs⟩ := segmentEdgeJacquetFiltration.{uF, uV, max uF uV} F T m r hr k hk
    (swappedFactors T hr k hk σ) Y hY₀ hY₁
  exact ⟨Y, N, e, s, hs, SmoothRep.hom (edgeQuotientMap T B k hk σ j W),
    edgeQuotientMap_surjective T B k hk σ j W⟩

end Langlands.AllFieldBZ.Classification.SegmentEdge
