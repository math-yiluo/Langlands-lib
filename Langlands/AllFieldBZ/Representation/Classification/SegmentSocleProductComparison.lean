import Langlands.AllFieldBZ.Representation.Classification.SegmentProductDatum
import Langlands.AllFieldBZ.Representation.Classification.SegmentSocleExistenceStatement
import Langlands.Representation.Classification.SegmentHeadDecreasingSocle

/-! Realization of segment lists and invariance under the choice of their socles. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory

namespace Langlands.AllFieldBZ.LocalFieldPackage.TopologicalData

open Langlands.AllFieldBZ.Classification (SegmentSocleExistenceStatement)
open Langlands.GeneralLinear

universe uF uV

variable {F : LocalFieldPackage.{uF}} {T : F.TopologicalData}

/-- Two actual socles of the same segment are isomorphic. -/
theorem segmentSocle_nonempty_iso {Δ : Segment.{uV,uF} T}
    {A B : letI := T.topology; SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier)}
    (hA : T.IsSegmentSocle Δ A) (hB : T.IsSegmentSocle Δ B) : Nonempty (A ≅ B) := by
  let _ := T.topology
  obtain ⟨P, hP, hsA⟩ := hA
  obtain ⟨Q, hQ, hsB⟩ := hB
  let e := T.segmentInducedIsoOfRepresented Δ hQ hP
  obtain ⟨hI, j, hj, _⟩ := hsB
  let E := SmoothRep.equivOfIso e
  obtain ⟨f⟩ := hsA.nonempty_equiv_of_subrepresentation hI
    (E.toIntertwiningMap.comp j) (E.injective.comp hj)
  exact ⟨SmoothRep.mkIso f.symm⟩

namespace SegmentProductDatum

variable (hex : SegmentSocleExistenceStatement.{uF,uV} F T)

/-- Choose actual segment socles for an ordered list with its prescribed degree. -/
def ofSegmentList (l : List (Segment.{uV,uF} T)) {n : ℕ}
    (hn : (l.map Segment.degree).sum = n) : SegmentProductDatum.{uV,uF} T n where
  length := l.length
  segments := l.get
  degree_sum := by
    rw [← hn, ← List.sum_ofFn]
    congr 1
    exact List.ofFn_getElem_eq_map l Segment.degree
  blocks i := (hex (l.get i)).choose

theorem ofFn_segments_ofSegmentList (l : List (Segment.{uV,uF} T)) {n : ℕ}
    (hn : (l.map Segment.degree).sum = n) :
    List.ofFn (ofSegmentList hex l hn).segments = l :=
  List.ofFn_get l

theorem hasSegmentSocles_ofSegmentList (l : List (Segment.{uV,uF} T)) {n : ℕ}
    (hn : (l.map Segment.degree).sum = n) : (ofSegmentList hex l hn).HasSegmentSocles :=
  fun i => (hex (l.get i)).choose_spec

/-- The degrees of an ordered datum add to its total degree. -/
theorem sum_map_degree_ofFn {n : ℕ} (d : SegmentProductDatum.{uV,uF} T n) :
    ((List.ofFn d.segments).map Segment.degree).sum = n := by
  rw [List.map_ofFn, List.sum_ofFn]
  exact d.degree_sum

theorem sum_rank_eq {n : ℕ} (d : SegmentProductDatum.{uV,uF} T n) :
    ∑ i, (d.segments i).rank = ((List.ofFn d.segments).map Segment.rank).sum := by
  rw [List.map_ofFn, List.sum_ofFn]
  rfl

/-- Identify the two entries of a two-segment datum from its list, and conversely. -/
theorem ofFn_segments_eq_pair {n : ℕ} (d : SegmentProductDatum.{uV,uF} T n)
    (h₂ : d.length = 2) (Δ Γ : Segment.{uV,uF} T) :
    List.ofFn d.segments = [Δ, Γ] ↔
      d.segments ⟨0, by omega⟩ = Δ ∧ d.segments ⟨1, by omega⟩ = Γ := by
  obtain ⟨r, Δs, hs, b⟩ := d
  dsimp only at h₂ ⊢
  subst h₂
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  simp only [List.cons.injEq, and_true]
  rfl

/-- Actual products with the same ordered segment list are isomorphic. -/
theorem nonempty_iso_of_ofFn_segments_eq {n : ℕ}
    {d₁ d₂ : SegmentProductDatum.{uV,uF} T n}
    (h : List.ofFn d₁.segments = List.ofFn d₂.segments)
    (h₁ : d₁.HasSegmentSocles) (h₂ : d₂.HasSegmentSocles) : Nonempty (d₁.induced ≅ d₂.induced) := by
  let _ := T.topology
  obtain ⟨r₁, Δ₁, hs₁, b₁⟩ := d₁
  obtain ⟨r₂, Δ₂, hs₂, b₂⟩ := d₂
  have hr : r₁ = r₂ := by simpa only [List.length_ofFn] using congrArg List.length h
  subst hr
  have hΔ : Δ₁ = Δ₂ := List.ofFn_injective h
  subst hΔ
  let e : ∀ i, b₁ i ≅ b₂ i := fun i => (segmentSocle_nonempty_iso (h₁ i) (h₂ i)).some
  exact ⟨(T.normalizedProductInductionFunctor _).mapIso (Pi.isoMk e)⟩

end SegmentProductDatum

end Langlands.AllFieldBZ.LocalFieldPackage.TopologicalData
