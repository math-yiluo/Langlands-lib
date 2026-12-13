import Langlands.AllFieldBZ.Representation.Classification.SpecialEmbeddingPiece
import Langlands.AllFieldBZ.Representation.Classification.SegmentFullJacquetProof
import Langlands.AllFieldBZ.Representation.Tensor.FlattenedGLRefinement
import Langlands.Representation.Category.SubquotientLengthTwo
import Langlands.Representation.CuspidalSupport.AssociationReduction

/-! The tensor and individual cuspidal factors of a full geometric piece. -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

namespace Langlands.AllFieldBZ.Classification.SpecialEmbedding

open Langlands.GeneralLinear Langlands.Geometric Langlands.CuspidalSupport _root_.CategoryTheory
open LocalFieldPackage.TopologicalData
open Langlands.AllFieldBZ.Classification.SegmentProductCuspidalEmbedding (memberRefinement)
open Langlands.AllFieldBZ.CuspidalSupport (geometricPieceSmoothFunctor
  geometricPieceSmoothFunctor_obj_toRep)
open Langlands.AllFieldBZ.Geometric (wholeLeviGeometricPieceEquiv)

universe uF uV
variable {F : LocalFieldPackage.{uF}} {T : F.TopologicalData}

private theorem fullTensor {n : ℕ} (d : T.SegmentProductDatum.{uV,uF} n)
    (A : letI := T.topology
      ∀ j, SupercuspidalRep.{uF,uV} (F := F.Carrier) (n := (d.segments j).rank))
    (hA : ∀ j, (d.segments j).base.IsRepresentedBy (A j))
    (hh : letI := T.topology; ∀ j, Langlands.Classification.IsIrreducibleHead
      (T.segmentInduced (d.segments j) (A j)).representation (d.blocks j).representation) :
    letI := T.topology
    let S := memberRefinement d
    Nonempty (Representation.Equiv ((T.normalizedRefinedJacquet d.shape S (FiniteTensor.externalSmoothObject
      d.blocks).representation).comp (flattenedLeviEquiv F.Carrier d.shape S).toMonoidHom)
      (FiniteTensor.external (fun k => (memberRepresentatives d A k).obj.representation))) := by
  let := T.topology
  let S := memberRefinement d
  let B := d.shape.flatten S
  let e := d.shape.flattenBlockEquiv S
  let σ : ∀ k, SmoothRep.{0,uF,uV} ℂ (GeneralLinear (B.size k) F.Carrier) :=
    fun k => (memberRepresentatives d A k).obj
  let τ := fun j k => (d.shape.flatten_size_flattenBlockEquiv S ⟨j,k⟩ ▸ σ (e ⟨j,k⟩) :
    SmoothRep.{0,uF,uV} ℂ (GeneralLinear ((S j).size k) F.Carrier))
  let H : ∀ j, (T.normalizedJacquet (S j) (d.blocks j).obj.ρ).Equiv
      (FiniteTensor.external (fun i => (τ j i).representation)) := by
    intro j
    have hq : Langlands.Classification.IsIrreducibleQuotient
        (T.segmentInduced (d.segments j) (A j)).representation (d.blocks j).representation :=
      ⟨(hh j).1, (hh j).2.choose, (hh j).2.choose_spec.1⟩
    let h := ((segmentFullJacquet F T (d.segments j) (A j) (d.blocks j) (hA j)).2 hq).some
    refine h.trans (FiniteTensorFiltration.externalCongr (fun k => ?_))
    exact SmoothRep.equivOfIso (memberRankIso T
      (fun q : (j : Fin d.shape.length) × Fin (S j).length => (S q.1).size q.2)
      (fun q => (T.segmentFactor (d.segments q.1) (A q.1) q.2.rev).obj)
      (e.symm_apply_apply ⟨j,k⟩)).symm
  let X' := FiniteTensor.external
    (fun j => FiniteTensor.external (fun i => (τ j i).representation))
  let e2 := (RefinedJacquetTensor.localFieldRefinedJacquetTensor F.Carrier T n
    d.shape S (fun j => (d.blocks j).obj)).some.val.trans
    (FiniteTensorFiltration.compCongr (FiniteTensorFiltration.externalCongr H)
      (refinedLeviEquiv F.Carrier d.shape S).symm.toMonoidHom)
  let e3 : Representation.Equiv ((X'.comp (refinedLeviEquiv F.Carrier d.shape S).symm.toMonoidHom).comp
      (flattenedLeviEquiv F.Carrier d.shape S).toMonoidHom)
      (X'.comp (flattenedLeviProductEquiv F.Carrier d.shape S).toMonoidHom) :=
    Representation.Equiv.mk (LinearEquiv.refl ℂ _) (fun g => by
      apply LinearMap.ext
      intro v
      simp [flattenedLeviEquiv])
  let e4 := Langlands.AllFieldBZ.FiniteTensor.flattenedTensorRegroupEquiv F T d.shape S σ
  exact ⟨((FiniteTensorFiltration.compCongr e2
      (flattenedLeviEquiv F.Carrier d.shape S).toMonoidHom).trans e3).trans e4.symm⟩

theorem identify {n : ℕ} (hn : 0 < n) (d : T.SegmentProductDatum.{uV,uF} n)
    (hd : Heads d) (C : BlockShape n)
    (hl : C.length = (d.shape.flatten (memberRefinement d)).length)
    (Y : letI := T.topology; SmoothRep.{0,uF,max uF uV} ℂ (C.Levi F.Carrier))
    (hi : letI := T.topology; Y.IsIrreducible)
    (hq : letI := T.topology; IsLeviQuasicuspidal C Y.representation)
    (hy : letI := T.topology; SmoothRep.IsSubquotient Y ((T.normalizedJacquetFunctor C).obj d.induced)) :
    letI := T.topology
    ∃ (w : MinimalRepresentatives d.shape C)
      (hc : ConjugatesLevi (F := F.Carrier) (d.shape.flatten (memberRefinement d)) C w.val)
      (A : ∀ j, SupercuspidalRep.{uF,uV} (F := F.Carrier) (n := (d.segments j).rank)),
      (∀ j, (d.segments j).base.IsRepresentedBy (A j)) ∧
      Nonempty ((transport _ _ w.val hc (FiniteTensor.external
        (fun k => (memberRepresentatives d A k).obj.representation))).Equiv Y.representation) := by
  let := T.topology
  obtain ⟨w,R,hS,hR,hc,h⟩ := extractFull hn d hd C hl Y hi hq hy
  choose A hA hh using hd
  let S := memberRefinement d
  let X := FiniteTensor.externalSmoothObject d.blocks
  let Q := (geometricPieceSmoothFunctor F T d.shape C w.val S R hS hR).obj X
  let E := wholeLeviGeometricPieceEquiv T d.shape C w.val S R hS hR hc X
  let E' := E.trans (transportEquiv w.val hc (fullTensor d A hA hh).some)
  have he := geometricPieceSmoothFunctor_obj_toRep F T d.shape C w.val S R hS hR X
  let eQ := Representation.equivOfIso (eqToIso he)
  have hiQ : Q.IsIrreducible := by
    apply (CentralEigenspaceSplitting.isIrreducible_iff_of_equiv (eQ.trans E')).mpr
    apply (Langlands.CuspidalSupport.isIrreducible_transport w.val hc _).mpr
    exact (Langlands.AllFieldBZ.CuspidalSupport.glCuspidalTensor.{uV,uF}
      F T n hn (d.shape.flatten S) (memberRepresentatives d A)).1
  obtain ⟨i⟩ := SmoothRep.nonempty_iso_of_isSubquotient_of_isIrreducible hiQ hi h
  exact ⟨w,hc,A,hA,⟨(eQ.trans E').symm.trans (SmoothRep.equivOfIso i.symm)⟩⟩

/-- Conjugate tensors identify individual classes along the specified block map. -/
theorem classes {n k l : ℕ} (ρ : Fin k → CuspidalDatum.{uV,uF} T)
    (ρ' : Fin l → CuspidalDatum.{uV,uF} T) (h : ∑ i, (ρ i).rank = n) (h' : ∑ i, (ρ' i).rank = n)
    (A : letI := T.topology; ∀ i, SupercuspidalRep.{uF,uV} (F := F.Carrier) (n := (ρ i).rank))
    (A' : letI := T.topology; ∀ i, SupercuspidalRep.{uF,uV} (F := F.Carrier) (n := (ρ' i).rank))
    (hA : ∀ i, (ρ i).IsRepresentedBy (A i)) (hA' : ∀ i, (ρ' i).IsRepresentedBy (A' i))
    (w : Equiv.Perm (Fin n))
    (hw : ConjugatesLevi (F := F.Carrier) (T.cuspidalShape ρ h) (T.cuspidalShape ρ' h') w)
    (E : letI := T.topology; (transport _ _ w hw (FiniteTensor.external
      (fun i => (A i).obj.representation))).Equiv (FiniteTensor.external
        (fun i => (A' i).obj.representation))) :
    ∀ i, ρ i = ρ' (blockMap (T.cuspidalShape ρ h) (T.cuspidalShape ρ' h') w i) := by
  let := T.topology
  have : ∀ i, Nontrivial (A i).obj := fun i =>
    nontrivial_of_isIrreducible (A i).obj.representation (hρ := (A i).property.1)
  have key : ∀ i,
      ρ i = ρ' (blockMap (T.cuspidalShape ρ h) (T.cuspidalShape ρ' h') w i) := by
    intro i
    have hE : Nonempty (Representation.Equiv
        ((A i).obj.representation.comp (factorHom hw i))
        (A' (blockMap (T.cuspidalShape ρ h) (T.cuspidalShape ρ' h') w i)).obj.representation) := by
      refine nonempty_equiv_of_factor_actions (V := fun i => (A i).obj)
        (W := fun j => (A' j).obj)
        (hρ := isIrreducible_comp_of_surjective (A i).obj.representation
          (hρ := (A i).property.1) (factorHom hw i) (factorHom_surjective hw i))
        (hσ := (A' (blockMap (T.cuspidalShape ρ h) (T.cuspidalShape ρ' h') w i)).property.1)
        ?_ ?_
        (equivComp E (MonoidHom.mulSingle _
          (blockMap (T.cuspidalShape ρ h) (T.cuspidalShape ρ' h') w i)))
      -- Elaborating the lemmas before unifying with the goals avoids slow unification.
      · intro g v
        have hl := external_leviConjugation_symm_mulSingle (fun i => (A i).obj.representation)
          hw i g v
        exact hl
      · intro g v
        have hl := external_mulSingle_tprod (fun j => (A' j).obj.representation)
          (blockMap (T.cuspidalShape ρ h) (T.cuspidalShape ρ' h') w i) g v
        exact hl
    obtain ⟨E'⟩ := hE
    exact Langlands.AllFieldBZ.CuspidalSupport.cuspidalDatum_eq_of_equiv (A i)
      (A' (blockMap (T.cuspidalShape ρ h) (T.cuspidalShape ρ' h') w i)) (hA i)
      (hA' _) (blockPositionEquiv hw i) (factorHom hw i)
      (fun g x y => factorHom_apply_entry hw i g x y) E'
  exact key

end Langlands.AllFieldBZ.Classification.SpecialEmbedding
