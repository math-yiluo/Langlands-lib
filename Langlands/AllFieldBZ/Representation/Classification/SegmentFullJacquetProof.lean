import Langlands.AllFieldBZ.Representation.Classification.AdjacentSupercuspidalProductStructureProof
import Langlands.AllFieldBZ.Representation.Classification.SegmentFullJacquetStatement
import Langlands.AllFieldBZ.Representation.Classification.SegmentFullJacquetAssembly
import Langlands.AllFieldBZ.Representation.Classification.SegmentHeadExistenceProof
import Langlands.AllFieldBZ.Representation.Classification.SegmentOppositeEndpointsProof
import Langlands.Representation.Classification.SegmentSocleDecreasingHead

/-! The actual full Jacquet modules of the two segment endpoints. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

namespace Langlands.AllFieldBZ.Classification

open Langlands.GeneralLinear LocalFieldPackage.TopologicalData
open Langlands.AllFieldBZ.Classification.SegmentFullJacquet
  (twistedFactor twistedFactors subrepresentation_jacquet_equiv)
open SegmentEdge (EdgeQuotientData edgeQuotientData)

universe uF uV

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)

private theorem adjacent_twist {m r : ℕ}
    (A : letI := T.topology; SupercuspidalRep.{uF, uV} (F := F.Carrier) (n := r))
    {i j : Fin m} (h : j.val = i.val + 1) :
    letI := T.topology
    (twistedFactor T A (j.val : ℝ)).isoClass =
      T.supercuspidalClassRealPowerTwist r 1 (twistedFactor T A (i.val : ℝ)).isoClass := by
  let := T.topology
  change T.supercuspidalClassRealPowerTwist r (j.val : ℝ) A.isoClass =
    T.supercuspidalClassRealPowerTwist r 1
      (T.supercuspidalClassRealPowerTwist r (i.val : ℝ) A.isoClass)
  rw [T.supercuspidalClassRealPowerTwist_add, add_comm]
  exact congrArg (fun s : ℝ => T.supercuspidalClassRealPowerTwist r s A.isoClass)
    (by exact_mod_cast h)

private theorem increasing_edges {m r : ℕ} (hr : 0 < r)
    (h : AdjacentSupercuspidalProductStructureStatement.{uF, uV} F T)
    (A : letI := T.topology; SupercuspidalRep.{uF, uV} (F := F.Carrier) (n := r)) :
    EdgeQuotientData T hr (twistedFactors T A (1 : Equiv.Perm (Fin m))) := by
  let := T.topology
  exact edgeQuotientData T hr h (fun i : Fin m => twistedFactor T A (i.val : ℝ))
    (fun k hk => Or.inl (adjacent_twist T A (i := ⟨k, by omega⟩) (j := ⟨k + 1, hk⟩) rfl))

private theorem decreasing_edges {m r : ℕ} (hr : 0 < r)
    (h : AdjacentSupercuspidalProductStructureStatement.{uF, uV} F T)
    (A : letI := T.topology; SupercuspidalRep.{uF, uV} (F := F.Carrier) (n := r)) :
    EdgeQuotientData T hr (twistedFactors T A (Fin.revPerm : Equiv.Perm (Fin m))) := by
  let := T.topology
  refine edgeQuotientData T hr h (fun i : Fin m => twistedFactor T A (i.rev.val : ℝ))
    (fun k hk => Or.inr (adjacent_twist T A ?_))
  simp only [Fin.val_rev]
  omega

private theorem quotient_is_decreasing_subrepresentation (Δ : Segment.{uV, uF} T)
    (A : letI := T.topology; SupercuspidalRep.{uF, uV} (F := F.Carrier) (n := Δ.rank))
    (hA : Δ.base.IsRepresentedBy A)
    (π : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier)) :
    letI := T.topology
    Langlands.Classification.IsIrreducibleQuotient
        (T.segmentInduced Δ A).representation π.representation →
      Langlands.Classification.IsIrreducibleSubrepresentation
        (T.segmentInducedDown Δ A).representation π.representation := by
  let := T.topology
  rintro ⟨hπ, q, hq⟩
  obtain ⟨Q, hQ⟩ := segmentHeadExistence.{uF, uV} T Δ
  have hDown := ((segmentOppositeEndpoints.{uF, uV} T Δ A hA Q).2).mp hQ
  obtain ⟨_, j, hj, _⟩ := hDown
  obtain ⟨A', hA', hQ'⟩ := hQ
  let E := SmoothRep.equivOfIso (T.segmentInducedIsoOfRepresented Δ hA' hA)
  have hHead := Langlands.Classification.IsIrreducibleHead.of_equiv E hQ'
  obtain ⟨e⟩ := Langlands.Classification.IsIrreducibleHead.nonempty_equiv_of_quotient hHead hπ q hq
  exact ⟨hπ, j.comp e.toIntertwiningMap, hj.comp e.injective⟩

/-- The two full Jacquet formulas follow from the adjacent pair structure. -/
theorem segmentFullJacquet_of_adjacent
    (h : AdjacentSupercuspidalProductStructureStatement.{uF, uV} F T) :
    SegmentFullJacquetStatement.{uF, uV} F T := by
  let := T.topology
  intro Δ A π hA B P J X Y
  constructor
  · intro hπ
    exact subrepresentation_jacquet_equiv T Δ.length_pos Δ.rank_pos A 1
      (increasing_edges T Δ.rank_pos h A) π hπ
  · intro hπ
    exact subrepresentation_jacquet_equiv T Δ.length_pos Δ.rank_pos A Fin.revPerm
      (decreasing_edges T Δ.rank_pos h A) π (quotient_is_decreasing_subrepresentation T Δ A hA π hπ)

/-- The equal-block normalized Jacquet formulas for both actual segment endpoints. -/
theorem segmentFullJacquet (F : LocalFieldPackage.{uF}) (T : F.TopologicalData) :
    SegmentFullJacquetStatement.{uF, uV} F T :=
  segmentFullJacquet_of_adjacent T (adjacentSupercuspidalProductStructure F T)

end Langlands.AllFieldBZ.Classification
