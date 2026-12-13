import Langlands.AllFieldBZ.Representation.Classification.SpecialEmbeddingScores
import Langlands.AllFieldBZ.Representation.Classification.SegmentProductCuspidalEmbedding
import Langlands.AllFieldBZ.Representation.Classification.SegmentOppositeEndpointsProof

/-! Decreasing words for segment heads and products of these words. -/
noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AllFieldBZ.Classification.SpecialEmbedding

open Langlands.AllFieldBZ.Classification.SegmentProductCuspidalEmbedding (memberRefinement normalizedProductInducedMap_injective EmbedsCuspidal)

open CategoryTheory Langlands.GeneralLinear Langlands.Geometric LocalFieldPackage.TopologicalData
open Langlands.Classification.SegmentProductCuspidalEmbedding (ofFn_multiset_eq_sum)

universe uF uV

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)

variable {T}

def Heads {n : ℕ} (d : T.SegmentProductDatum.{uV,uF} n) : Prop :=
  ∀ i, T.IsSegmentHead (d.segments i) (d.blocks i)

def Ordered {n : ℕ} (d : T.SegmentProductDatum.{uV,uF} n) : Prop :=
  Antitone (fun i => mean (d.segments i))

/-- All members of all segments, in decreasing order within each segment. -/
def memberFamily {n : ℕ} (d : T.SegmentProductDatum.{uV, uF} n) :
    Fin (d.shape.flatten (memberRefinement d)).length → CuspidalDatum.{uV, uF} T :=
  fun k =>
    let q := (d.shape.flattenBlockEquiv (memberRefinement d)).symm k
    down (d.segments q.1) q.2

theorem memberFamily_sum {n : ℕ} (d : T.SegmentProductDatum.{uV, uF} n) :
    ∑ k, (memberFamily d k).rank = n :=
  (d.shape.flatten (memberRefinement d)).sum_eq

/-- Twists of supplied representatives of the bases. -/
def memberRepresentatives {n : ℕ} (d : T.SegmentProductDatum.{uV, uF} n)
    (A : letI := T.topology
      ∀ j, SupercuspidalRep.{uF, uV} (F := F.Carrier) (n := (d.segments j).rank)) :
    letI := T.topology
    ∀ k, SupercuspidalRep.{uF, uV} (F := F.Carrier) (n := (memberFamily d k).rank) :=
  letI := T.topology
  fun k =>
    let q := (d.shape.flattenBlockEquiv (memberRefinement d)).symm k
    T.segmentFactor (d.segments q.1) (A q.1) q.2.rev

theorem memberRepresentatives_represent {n : ℕ} (d : T.SegmentProductDatum.{uV, uF} n)
    (A : letI := T.topology
      ∀ j, SupercuspidalRep.{uF, uV} (F := F.Carrier) (n := (d.segments j).rank))
    (hA : ∀ j, (d.segments j).base.IsRepresentedBy (A j)) :
    ∀ k, (memberFamily d k).IsRepresentedBy (memberRepresentatives d A k) := by
  let := T.topology
  intro k
  let q := (d.shape.flattenBlockEquiv (memberRefinement d)).symm k
  exact T.segmentFactor_isRepresentedBy (d.segments q.1) (hA q.1) q.2.rev

variable (T) in
def memberRankIso {ι : Type} (r : ι → ℕ)
    (σ : letI := T.topology
      ∀ i, SmoothRep.{0, uF, uV} ℂ (GeneralLinear (r i) F.Carrier))
    {i j : ι} (h : i = j) :
    letI := T.topology
    (congrArg r h ▸ σ i) ≅ σ j := by
  subst j
  exact Iso.refl _

/-- The supercuspidal product of all members is the product of the segment
inductions. -/
theorem memberInducedIso {n : ℕ} (d : T.SegmentProductDatum.{uV, uF} n)
    (A : letI := T.topology
      ∀ j, SupercuspidalRep.{uF, uV} (F := F.Carrier) (n := (d.segments j).rank)) :
    letI := T.topology
    Nonempty (T.cuspidalProductInduced (memberFamily d) (memberFamily_sum d)
      (memberRepresentatives d A) ≅
      (T.normalizedProductInductionFunctor d.shape).obj
        (fun j => T.segmentInducedDown (d.segments j) (A j))) := by
  let := T.topology
  let S := memberRefinement d
  let B := d.shape.flatten S
  let e := d.shape.flattenBlockEquiv S
  let σ : ∀ k, SmoothRep.{0, uF, uV} ℂ (GeneralLinear (B.size k) F.Carrier) :=
    fun k => (memberRepresentatives d A k).obj
  let h (q : (j : Fin d.shape.length) × Fin (S j).length) :
      (S q.1).size q.2 = B.size (e q) :=
    (d.shape.flatten_size_flattenBlockEquiv S q).symm
  obtain ⟨ereg⟩ := Parabolic.orderedProductRegrouping.{uF, uV} F T
    n B d.shape S e h (fun j k x => d.shape.index_index_eq_flatten S ⟨j, k⟩ x) σ
  refine ⟨ereg ≪≫ (T.normalizedProductInductionFunctor d.shape).mapIso
    (Pi.isoMk fun j => ?_)⟩
  apply (T.normalizedProductInductionFunctor (S j)).mapIso
  apply Pi.isoMk
  intro k
  exact memberRankIso T
    (fun q : (j : Fin d.shape.length) × Fin (S j).length => (S q.1).size q.2)
    (fun q => (T.segmentFactor (d.segments q.1) (A q.1) q.2.rev).obj)
    (e.symm_apply_apply ⟨j, k⟩)

theorem memberFamily_content {n : ℕ} (d : T.SegmentProductDatum.{uV, uF} n) :
    (List.ofFn (memberFamily d) : Multiset _) = d.multisegment.cuspidalContent := by
  let S := memberRefinement d
  let e := d.shape.flattenBlockEquiv S
  calc
    (List.ofFn (memberFamily d) : Multiset _) =
        ∑ k, ({memberFamily d k} : Multiset _) := ofFn_multiset_eq_sum _
    _ = ∑ q : (j : Fin d.shape.length) × Fin (S j).length,
        ({down (d.segments q.1) q.2} : Multiset _) :=
      Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
    _ = ∑ j, ∑ k : Fin (S j).length,
        ({down (d.segments j) k} : Multiset _) :=
      Fintype.sum_sigma' (fun j (k : Fin (S j).length) =>
        ({down (d.segments j) k} : Multiset _))
    _ = ∑ j, (d.segments j).cuspidalContent :=
      Finset.sum_congr rfl (fun j _ => by
        refine Eq.trans ?_ (ofFn_multiset_eq_sum (fun i : Fin (d.segments j).length =>
          (d.segments j).member i)).symm
        exact Equiv.sum_comp Fin.revPerm (fun i : Fin (d.segments j).length =>
          ({(d.segments j).member i} : Multiset _)))
    _ = d.multisegment.cuspidalContent := by
      simp only [SegmentProductDatum.multisegment, Multisegment.cuspidalContent,
        Multiset.map_coe, List.map_ofFn, Multiset.sum_coe, List.sum_ofFn, Function.comp_apply]

/-- The embedding for a prescribed family of base representatives. -/
theorem wordEmbedding {n : ℕ} (d : T.SegmentProductDatum.{uV,uF} n) (hd : Heads d)
    (A : letI := T.topology
      ∀ j, SupercuspidalRep.{uF, uV} (F := F.Carrier) (n := (d.segments j).rank))
    (hA : ∀ j, (d.segments j).base.IsRepresentedBy (A j)) :
    letI := T.topology
    ∃ f : d.induced ⟶ T.cuspidalProductInduced (memberFamily d) (memberFamily_sum d)
      (memberRepresentatives d A), Function.Injective (SmoothRep.hom f) := by
  let := T.topology
  have hsoc := fun j => (segmentOppositeEndpoints T (d.segments j) (A j) (hA j)
    (d.blocks j)).2.mp (hd j)
  obtain ⟨e⟩ := memberInducedIso d A
  let ι : ∀ j, (d.blocks j).representation.IntertwiningMap
      (T.segmentInducedDown (d.segments j) (A j)).representation :=
    fun j => (hsoc j).2.choose
  have hι : ∀ j, Function.Injective (ι j) := fun j => (hsoc j).2.choose_spec.1
  let J : d.induced ⟶ (T.normalizedProductInductionFunctor d.shape).obj
      (fun j => T.segmentInducedDown (d.segments j) (A j)) :=
    SmoothRep.ofHom (T.normalizedProductInducedMap d.shape ι)
  refine ⟨J ≫ e.inv, ?_⟩
  exact (SmoothRep.hom_hom_injective e.symm).comp
    (normalizedProductInducedMap_injective d.shape ι hι : _)

theorem headSupport {n : ℕ} (d : T.SegmentProductDatum.{uV,uF} n) (hd : Heads d) :
    EmbedsCuspidal T d.induced d.multisegment.cuspidalContent := by
  let := T.topology
  have h := hd
  choose A hA _ using h
  exact ⟨_, memberFamily d, memberFamily_sum d, memberRepresentatives d A,
    memberRepresentatives_represent d A hA, memberFamily_content d, wordEmbedding d hd A hA⟩

end Langlands.AllFieldBZ.Classification.SpecialEmbedding
