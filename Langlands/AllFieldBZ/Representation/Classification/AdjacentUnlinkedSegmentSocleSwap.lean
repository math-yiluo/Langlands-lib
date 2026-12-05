import Langlands.AllFieldBZ.Representation.Classification.AdjacentSegmentSwapLifting
import Langlands.AllFieldBZ.Representation.Classification.UnlinkedSegmentSocleProductIrreducibleStatement
import Langlands.Representation.Aubert.LocalFieldReversedProductConstituents
import Langlands.Representation.Classification.TwoSegmentSocleCommutationProof

/-! Actual isomorphisms for adjacent unlinked segment-socle factors. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory

namespace Langlands.AllFieldBZ.Classification

open Langlands.GeneralLinear LocalFieldPackage.TopologicalData AdjacentSegmentSwapLifting
open Langlands.Classification (adjacentSwap_zero_eq_revPerm)

universe uF uV

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)

/-- The two orders of a two-entry datum of segment socles have the same
actual composition factors. -/
theorem sameFactors_swap_two {n : ℕ} (hn : 0 < n) (d : SegmentProductDatum.{uV,uF} T n)
    (hl : d.length = 2) (hd : d.HasSegmentSocles) :
    letI := T.topology
    HaveSameJordanHolderFactors d.induced.obj
      (d.permute (d.shape.adjacentSwap 0 (by change 0 + 1 < d.length; omega))).induced.obj := by
  let _ := T.topology
  have hs : d.shape.length = 2 := hl
  have hswap : d.shape.adjacentSwap 0 (by change 0 + 1 < d.length; omega) = Fin.revPerm :=
    adjacentSwap_zero_eq_revPerm d.shape hs
  rw [hswap]
  exact Aubert.LocalFieldGraded.sameFactors_reverseProduct T hn d.shape d.blocks
    (fun i => (hd i).choose_spec.2.1)

private theorem twoSegmentSocles_unlinked {n : ℕ} (d : SegmentProductDatum.{uV,uF} T n)
    (hl : d.length = 2)
    (h : ¬ (d.segments ⟨0, by omega⟩).IsLinked (d.segments ⟨1, by omega⟩)) :
    ∀ i j, ¬ (d.segments i).IsLinked (d.segments j) := by
  have htwo (i : Fin d.length) : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
    have := i.isLt
    rcases (show i.val = 0 ∨ i.val = 1 by omega) with h₀ | h₁
    · exact Or.inl (Fin.ext h₀)
    · exact Or.inr (Fin.ext h₁)
  intro i j
  rcases htwo i with rfl | rfl <;> rcases htwo j with rfl | rfl
  · exact Segment.not_isLinked_self _
  · exact h
  · exact fun h' => h h'.symm
  · exact Segment.not_isLinked_self _

/-- The two orders of a pair of unlinked segment socles are isomorphic. -/
theorem twoSegmentSocleCommutation
    (hUnlinked : UnlinkedSegmentSocleProductIrreducibleStatement.{uF,uV} F T)
    {n : ℕ} (d : SegmentProductDatum.{uV,uF} T n)
    (hl : d.length = 2) (hd : d.HasSegmentSocles)
    (h : ¬ (d.segments ⟨0, by omega⟩).IsLinked (d.segments ⟨1, by omega⟩)) :
    letI := T.topology
    Nonempty (d.induced ≅ (d.permute (d.shape.adjacentSwap 0 (by change 0 + 1 < d.length; omega))).induced) := by
  let _ := T.topology
  let σ := d.shape.adjacentSwap 0 (by change 0 + 1 < d.length; omega)
  let e := d.permute σ
  have hU := twoSegmentSocles_unlinked T d hl h
  have hA : d.induced.IsIrreducible := hUnlinked n d hd hU
  have hB : e.induced.IsIrreducible := hUnlinked n e (hd.permute σ) (fun i j => hU (σ i) (σ j))
  have hn : 0 < n := by
    rw [← d.degree_sum]
    exact Finset.sum_pos (fun i _ => (d.segments i).degree_pos)
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hFactors := sameFactors_swap_two T hn d hl hd
  obtain ⟨f⟩ := nonempty_equiv_of_isIrreducible_of_sameFactors
    d.induced.obj e.induced.obj hA hB hFactors
  exact ⟨SmoothRep.mkIso f⟩

/-- Swapping adjacent unlinked factors preserves the actual normalized product. -/
theorem adjacentUnlinkedSegmentSocleSwap
    (hUnlinked : UnlinkedSegmentSocleProductIrreducibleStatement.{uF,uV} F T)
    {n : ℕ} (d : SegmentProductDatum.{uV,uF} T n) (hd : d.HasSegmentSocles)
    (j : ℕ) (hj : j + 1 < d.length)
    (hu : ¬ (d.segments ⟨j, by omega⟩).IsLinked (d.segments ⟨j + 1, hj⟩)) :
    letI := T.topology
    Nonempty (d.induced ≅ (d.permute (d.shape.adjacentSwap j hj)).induced) := by
  let _ := T.topology
  apply lift d j hj
  let m := mergedFiber d j hj
  have hm : m.length = 2 := mergedFiber_length d j hj
  have hU : ¬ (m.segments ⟨0, by omega⟩).IsLinked (m.segments ⟨1, by omega⟩) := by
    rw [mergedFiber_segments_zero, mergedFiber_segments_one]
    exact hu
  exact twoSegmentSocleCommutation T hUnlinked m hm (directFiber_socles d j hj hd _) hU

end Langlands.AllFieldBZ.Classification
