import Langlands.AllFieldBZ.Representation.Classification.LinkedSegmentSocleReverseProductStatement
import Langlands.AllFieldBZ.Representation.Classification.LinkedSegmentOverlapCase
import Langlands.AllFieldBZ.Representation.Classification.LinkedSegmentOverlapSplit

/-! The map to the union and optional intersection of a linked pair. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open CategoryTheory

namespace Langlands.AllFieldBZ.Classification

open Langlands.GeneralLinear LocalFieldPackage.TopologicalData QuotientHom
open Langlands.Classification.QuotientHom (ne_zero_of_surjective_of_nontrivial)

universe uF uV

variable {F : LocalFieldPackage.{uF}} {T : F.TopologicalData}

private theorem exists_ne_zero_of_juxtaposed
    (hOpp : SegmentOppositeEndpointsStatement.{uF,uV} F T)
    (hS : SegmentSocleExistenceStatement.{uF,uV} F T)
    {n : ℕ} (d e : SegmentProductDatum.{uV,uF} T n) (h₂ : d.length = 2)
    (hd : d.HasSegmentSocles) (he : e.HasSegmentSocles)
    (hp : (d.segments ⟨1, by omega⟩).Precedes (d.segments ⟨0, by omega⟩))
    (U : Segment.{uV,uF} T)
    (hs : (d.segments ⟨0, by omega⟩).IsUnionIntersectionReplacement
      (d.segments ⟨1, by omega⟩) U none)
    (hList : List.ofFn e.segments = [U]) :
    letI := T.topology
    ∃ f : d.induced.representation.IntertwiningMap e.induced.representation, f ≠ 0 := by
  let _ := T.topology
  have hdeg := e.sum_map_degree_ofFn
  rw [hList] at hdeg
  have hn : U.degree = n := by simpa only [List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero] using hdeg
  subst n
  obtain ⟨π, hπ⟩ := hS U
  let e₀ : SegmentProductDatum.{uV,uF} T U.degree :=
    ⟨1, fun _ => U, by simp, fun _ => π⟩
  have hList₀ : List.ofFn e₀.segments = [U] := by
    simp [e₀, List.ofFn_succ]
  obtain ⟨η⟩ := SegmentProductDatum.nonempty_iso_of_ofFn_segments_eq
    (d₁ := e₀) (d₂ := e) (hList₀.trans hList.symm) (fun _ => hπ) he
  let κ : e₀.induced ≅ π := SegmentProductOrderedAssembly.singletonIso e₀ rfl ⟨0, Nat.one_pos⟩
  let α := SmoothRep.equivOfIso (κ.symm ≪≫ η)
  obtain ⟨q, hq⟩ := exists_surjection_to_juxtaposed_union T hOpp U d h₂ hd hp hs.symm π hπ
  have hE : Nontrivial e.induced := segmentSocleProduct_nontrivial T e he
  let f := α.toIntertwiningMap.comp q
  exact ⟨f, ne_zero_of_surjective_of_nontrivial hE f (α.surjective.comp hq)⟩

/-- Zelevinsky's map from the reverse product of a linked pair to the product
of the union and any nonempty intersection. -/
theorem linkedSegmentSocleReverseProductQuotientHom_of
    (hOpp : SegmentOppositeEndpointsStatement.{uF,uV} F T)
    (hS : SegmentSocleExistenceStatement.{uF,uV} F T)
    (hDiv : DivisibleBlockSegmentJacquetStatement.{uF,uV} F T)
    (hId : Langlands.AllField.Geometric.IdentityCellQuotientStatement.{uF,max uF uV}) :
    LinkedSegmentSocleReverseProductQuotientHom.{uF,uV} F T := by
  let _ := T.topology
  intro n d h₂ hd hp U I e hs he he'
  cases I with
  | none => exact exists_ne_zero_of_juxtaposed hOpp hS d e h₂ hd he' hp U hs he
  | some J =>
    obtain ⟨q, hq, hqm, hJ, hpre, _, hrep, hdeg⟩ := exists_overlap_split hp hs
    exact exists_ne_zero_of_overlap hOpp hDiv hId d h₂ hd U J e q hq hqm hJ hpre hrep hdeg he he'

end Langlands.AllFieldBZ.Classification
