import Langlands.AllFieldBZ.Representation.Classification.DivisibleBlockSegmentInduction
import Langlands.AllFieldBZ.Representation.Classification.SegmentOppositeEndpointsStatement
import Langlands.AllFieldBZ.Representation.Classification.SegmentEdgeMaps

/-! Products of the segment socles of the consecutive decreasing blocks. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 350000

open CategoryTheory

namespace Langlands.AllFieldBZ.Classification

open Langlands.GeneralLinear LocalFieldPackage.TopologicalData DivisibleBlockSegmentJacquet

universe uF uV

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)

private theorem exists_surjective_block
    (hOpp : SegmentOppositeEndpointsStatement.{uF,uV} F T)
    (Γ : Segment.{uV,uF} T)
    (A : letI := T.topology; SupercuspidalRep.{uF,uV} (F := F.Carrier) (n := Γ.rank))
    (hA : Γ.base.IsRepresentedBy A)
    {r : ℕ} (hr : Γ.degree = r)
    (X : letI := T.topology; SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear r F.Carrier))
    (hX : T.IsSegmentSocle Γ (hr.symm ▸ X)) :
    letI := T.topology
    ∃ q : ((hr ▸ orderedSegmentInduced T true Γ A :
      SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear r F.Carrier))).representation.IntertwiningMap
        X.representation, Function.Surjective q := by
  let _ := T.topology
  subst r
  obtain ⟨_, q, hq, _⟩ := (hOpp Γ A hA X).1.mp hX
  exact ⟨q, hq⟩

/-- The decreasing segment induction surjects onto the normalized product of
its consecutive block socles in decreasing block order. -/
theorem segmentInducedDown_surjective_to_blockSocles
    (hOpp : SegmentOppositeEndpointsStatement.{uF,uV} F T)
    (Δ : Segment.{uV,uF} T)
    (A : letI := T.topology; SupercuspidalRep.{uF,uV} (F := F.Carrier) (n := Δ.rank))
    (hA : Δ.base.IsRepresentedBy A)
    (C : BlockShape Δ.degree) (hdiv : ∀ i, Δ.rank ∣ C.size i)
    (σ : letI := T.topology; ∀ i,
      SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear (C.size i) F.Carrier))
    (hσ : ∀ i, T.IsSegmentSocle (subsegment T true Δ C hdiv i)
      ((subsegment_degree T true Δ C hdiv i).symm ▸ σ i)) :
    letI := T.topology
    ∃ q : (orderedSegmentInduced T true Δ A).representation.IntertwiningMap
      ((T.normalizedProductInductionFunctor.{uF,max uF uV} C).obj σ).representation,
        Function.Surjective q := by
  let _ := T.topology
  let Γ := subsegment T true Δ C hdiv
  let hdeg := subsegment_degree T true Δ C hdiv
  let AΓ := subsegmentRepresentative T true Δ C hdiv A
  let σ₀ : ∀ i, SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear (C.size i) F.Carrier) :=
    fun i => hdeg i ▸ orderedSegmentInduced T true (Γ i) (AΓ i)
  have hBlock : ∀ i, ∃ q : (σ₀ i).representation.IntertwiningMap (σ i).representation,
      Function.Surjective q := fun i =>
    exists_surjective_block T hOpp (Γ i) (AΓ i)
      (subsegmentRepresentative_isRepresentedBy T true Δ C hdiv hA i) (hdeg i) (σ i) (hσ i)
  let g : σ₀ ⟶ σ := fun i => SmoothRep.ofHom (hBlock i).choose
  let P := T.normalizedProductInductionFunctor.{uF,max uF uV} C
  have hIso : Nonempty (orderedSegmentInduced T true Δ A ≅ P.obj σ₀) :=
    nonempty_segmentInduced_iso_subsegments T true Δ C hdiv A
  obtain ⟨e⟩ := hIso
  let f : (P.obj σ₀).representation.IntertwiningMap (P.obj σ).representation :=
    SmoothRep.hom (P.map g)
  have hg (i : Fin C.length) : Function.Surjective (SmoothRep.hom (g i)) :=
    (hBlock i).choose_spec
  have hf : Function.Surjective f := SegmentEdge.productInduction_map_surjective T C g hg
  let e' : (orderedSegmentInduced T true Δ A).representation.Equiv (P.obj σ₀).representation :=
    SmoothRep.equivOfIso e
  exact ⟨f.comp e'.toIntertwiningMap, hf.comp e'.surjective⟩

end Langlands.AllFieldBZ.Classification
