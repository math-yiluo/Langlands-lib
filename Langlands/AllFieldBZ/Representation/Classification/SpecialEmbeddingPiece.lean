import Langlands.AllFieldBZ.Representation.Classification.SpecialEmbeddingWord
import Langlands.AllFieldBZ.Representation.Classification.TwoSegmentShuffleAssembly
import Langlands.AllFieldBZ.Representation.CuspidalSupport.NonassociatedJacquetSubquotientsProof
import Langlands.AllFieldBZ.Representation.CuspidalSupport.CuspidalTensorAssociationProof
import Langlands.Representation.Classification.CuspidalProductDerivativeQuotientSupport
import Langlands.Representation.Filtration.ActualGradedExtraction

/-! Only the full splitting into members can contribute a cuspidal tensor of full length. -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

namespace Langlands.AllFieldBZ.Classification.SpecialEmbedding

open Langlands.GeneralLinear Langlands.Geometric CategoryTheory LocalFieldPackage.TopologicalData
open Langlands.CuspidalSupport (objectFiltrationAt ConjugatesLevi IsLeviQuasicuspidal blockImage_bijective
  refinedLevi_eq_top_of_refinedParabolic_eq_top subsingleton_of_isSubquotient)
open Langlands.AllFieldBZ.CuspidalSupport (geometricPieceSmoothFunctor geometricPieceInducingFunctor
  geometricPieceSmoothFunctor_obj_toRep padicProperRefinedInduction)
open Langlands.Classification.CuspidalProductDerivativeQuotientSupport (conjugatesLevi_flatten_of_target_top)
open Langlands.AllFieldBZ.Classification.SegmentProductCuspidalEmbedding (memberRefinement)

universe uF uV
variable {F : LocalFieldPackage.{uF}} {T : F.TopologicalData}

private theorem segmentJacquet_subsingleton_of_not_dvd
    (Δ : Segment.{uV,uF} T)
    (π : letI := T.topology; SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier))
    (hπ : T.IsSegmentHead Δ π) (C : BlockShape Δ.degree) (j : Fin C.length)
    (hdiv : ¬ Δ.rank ∣ C.size j) :
    letI := T.topology
    Subsingleton ((T.normalizedJacquetFunctor C).obj π) := by
  let _ := T.topology
  let A := hπ.choose
  obtain ⟨_, f, hf, _⟩ := (segmentOppositeEndpoints T Δ A hπ.choose_spec.1 π).2.mp hπ
  let B := BlockShape.uniform Δ.length Δ.rank Δ.rank_pos
  let factors := fun i : Fin Δ.length => T.segmentFactor Δ A i.rev
  let σ := FiniteTensor.externalSmoothObject (fun i => (factors i).obj)
  have hσ : IsLeviQuasicuspidal B σ.representation :=
    (Langlands.AllFieldBZ.CuspidalSupport.glCuspidalTensor.{uV,uF}
      F T Δ.degree Δ.degree_pos B factors).2.2
  have hsub : SmoothRep.IsSubquotient π (T.segmentInducedDown Δ A) :=
    SmoothRep.IsSubrepresentation.isSubquotient ⟨SmoothRep.ofHom f, hf⟩
  have hV : Langlands.AllFieldBZ.CuspidalSupport.UniformJacquetVanishingStatement.{uF,uV} F T :=
    Langlands.AllFieldBZ.CuspidalSupport.uniformJacquetVanishing F T
  exact hV
    Δ.degree Δ.rank B C (fun _ => rfl) j hdiv σ hσ π hsub

/-- Source refinements with a block of nondivisible size contribute zero. -/
theorem geometricPiece_subsingleton_of_not_dvd {n : ℕ}
    (d : SegmentProductDatum.{uV,uF} T n) (hd : Heads d)
    (C : BlockShape n) (w : Equiv.Perm (Fin n))
    (S : BlockRefinement d.shape) (R : BlockRefinement C)
    (hS : sourceLevi F.Carrier d.shape C w = refinedLevi F.Carrier d.shape S)
    (hR : sourceLevi F.Carrier C d.shape w⁻¹ = refinedLevi F.Carrier C R)
    (hdiv : ¬ ∀ j i, (d.segments j).rank ∣ (S j).size i) :
    letI := T.topology
    Subsingleton ((Langlands.AllFieldBZ.Geometric.geometricPieceFunctor T d.shape C w S R hS hR).obj
      (FiniteTensor.externalSmoothObject d.blocks)) := by
  let _ := T.topology
  push Not at hdiv
  obtain ⟨j, i, hji⟩ := hdiv
  apply SegmentEdge.geometricPiece_subsingleton T d.shape C w S R hS hR
  apply SegmentEdge.refinedJacquet_external_subsingleton T d.shape S d.blocks j
  exact segmentJacquet_subsingleton_of_not_dvd (d.segments j) (d.blocks j) (hd j) (S j) i hji

private theorem refinement_eq {n : ℕ} (d : T.SegmentProductDatum.{uV,uF} n)
    (S : BlockRefinement d.shape)
    (hdiv : ∀ j i, (d.segments j).rank ∣ (S j).size i)
    (hl : (d.shape.flatten S).length = (d.shape.flatten (memberRefinement d)).length) :
    S = memberRefinement d := by
  have hle (j : Fin d.shape.length) (i : Fin (S j).length) :
      (d.segments j).rank ≤ (S j).size i := Nat.le_of_dvd ((S j).positive i) (hdiv j i)
  have hlen (j : Fin d.shape.length) : (S j).length ≤ (memberRefinement d j).length := by
    apply Nat.le_of_mul_le_mul_right _ (d.segments j).rank_pos
    calc
      _ = ∑ _ : Fin (S j).length, (d.segments j).rank := by simp
      _ ≤ ∑ i, (S j).size i := Finset.sum_le_sum fun i _ => hle j i
      _ = _ := (S j).sum_eq
  funext j
  change (∑ i, (S i).length) = ∑ i, (memberRefinement d i).length at hl
  have hj : (S j).length = (memberRefinement d j).length :=
    (Finset.sum_eq_sum_iff_of_le (fun i _ => hlen i)).mp hl j (Finset.mem_univ _)
  refine BlockShape.ext_of_size hj (fun i => Eq.symm ?_)
  change (d.segments j).rank = (S j).size i
  refine (Finset.sum_eq_sum_iff_of_le (fun i _ => hle j i)).mp ?_ i (Finset.mem_univ _)
  rw [(S j).sum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hj]
  rfl

/-- An irreducible quasicuspidal subquotient occurs in a piece with whole target Levi. -/
private theorem extract {n : ℕ} (hn : 0 < n) (B C : BlockShape n)
    (X : letI := T.topology; SmoothRep.{0,uF,uV} ℂ (B.Levi F.Carrier))
    (Y : letI := T.topology; SmoothRep.{0,uF,max uF uV} ℂ (C.Levi F.Carrier))
    (hi : letI := T.topology; Y.IsIrreducible)
    (hq : letI := T.topology; IsLeviQuasicuspidal C Y.representation)
    (hy : letI := T.topology; SmoothRep.IsSubquotient Y ((T.normalizedJacquetFunctor C).obj
      ((T.normalizedParabolicInductionFunctor B).obj X))) :
    letI := T.topology
    ∃ (w : MinimalRepresentatives B C) (S : BlockRefinement B) (R : BlockRefinement C)
      (hS : sourceLevi F.Carrier B C w.val = refinedLevi F.Carrier B S)
      (hR : sourceLevi F.Carrier C B w.val⁻¹ = refinedLevi F.Carrier C R),
      ConjugatesLevi (F := F.Carrier) (B.flatten S) C w.val ∧
      SmoothRep.IsSubquotient Y ((geometricPieceSmoothFunctor F T B C w.val S R hS hR).obj X) := by
  let := T.topology
  obtain ⟨S, R, hS, hR, m, e, a, s, hs⟩ :=
    Langlands.AllFieldBZ.Geometric.padicGeometricLemma.{uF,uV} F T n hn B C
  let t := objectFiltrationAt s X
  obtain ⟨i, h⟩ := t.exists_smoothGradedObject_subquotient hi hy
  obtain ⟨j⟩ := hs i
  let w := e (a i)
  let Q := (geometricPieceSmoothFunctor F T B C w.val (S w) (R w)
    (hS w).2.1 (hR w).2.1).obj X
  have hQ := geometricPieceSmoothFunctor_obj_toRep F T B C w.val (S w) (R w)
      (hS w).2.1 (hR w).2.1 X
  have E : (t.smoothGradedObject i).representation.Equiv Q.representation :=
    Representation.equivOfIso (j.app X ≪≫ eqToIso hQ.symm)
  have hY := h.of_iso_right (SmoothRep.mkIso E)
  refine ⟨w, S w, R w, (hS w).2.1, (hR w).2.1, ?_, hY⟩
  apply conjugatesLevi_flatten_of_target_top B C _ _ (hS w).2.1
  rw [(hR w).2.1]
  apply refinedLevi_eq_top_of_refinedParabolic_eq_top
  by_contra hp
  have : Subsingleton Y := padicProperRefinedInduction.{uF,uV} F T n hn C (R w) hp
    ((geometricPieceInducingFunctor F T B C w.val (S w) (R w)
      (hS w).2.1 (hR w).2.1).obj X) Y hY hq
  let : Y.representation.IsIrreducible := hi
  exact (not_nontrivial_iff_subsingleton.mpr ‹Subsingleton Y›)
    (IsSimpleModule.nontrivial (MonoidAlgebra ℂ (C.Levi F.Carrier)) Y.representation.asModule)

/-- At full length, the source refinement is uniquely determined. -/
theorem extractFull {n : ℕ} (hn : 0 < n) (d : T.SegmentProductDatum.{uV,uF} n)
    (hd : Heads d) (C : BlockShape n)
    (hl : C.length = (d.shape.flatten (memberRefinement d)).length)
    (Y : letI := T.topology; SmoothRep.{0,uF,max uF uV} ℂ (C.Levi F.Carrier))
    (hi : letI := T.topology; Y.IsIrreducible)
    (hq : letI := T.topology; IsLeviQuasicuspidal C Y.representation)
    (hy : letI := T.topology; SmoothRep.IsSubquotient Y ((T.normalizedJacquetFunctor C).obj d.induced)) :
    letI := T.topology
    ∃ (w : MinimalRepresentatives d.shape C) (R : BlockRefinement C)
      (hS : sourceLevi F.Carrier d.shape C w.val = refinedLevi F.Carrier d.shape (memberRefinement d))
      (hR : sourceLevi F.Carrier C d.shape w.val⁻¹ = refinedLevi F.Carrier C R),
      ConjugatesLevi (F := F.Carrier) (d.shape.flatten (memberRefinement d)) C w.val ∧
      SmoothRep.IsSubquotient Y ((geometricPieceSmoothFunctor F T d.shape C w.val
        (memberRefinement d) R hS hR).obj (FiniteTensor.externalSmoothObject d.blocks)) := by
  let := T.topology
  obtain ⟨w,S,R,hS,hR,hc,h⟩ := extract (T := T) hn d.shape C
    (FiniteTensor.externalSmoothObject d.blocks) Y hi hq hy
  have he : S = memberRefinement d := by
    refine refinement_eq d S ?_ ((Fin.equiv_iff_eq.mp ⟨Equiv.ofBijective _ (blockImage_bijective hc)⟩).trans hl)
    by_contra hdiv
    have hz := geometricPiece_subsingleton_of_not_dvd d hd C w.val S R hS hR hdiv
    have : Subsingleton ((geometricPieceSmoothFunctor F T d.shape C w.val S R hS hR).obj
        (FiniteTensor.externalSmoothObject d.blocks)).obj := by
      rw [geometricPieceSmoothFunctor_obj_toRep]
      exact hz
    have hzero := subsingleton_of_isSubquotient h
    let : Y.representation.IsIrreducible := hi
    exact (not_nontrivial_iff_subsingleton.mpr hzero)
      (IsSimpleModule.nontrivial (MonoidAlgebra ℂ (C.Levi F.Carrier)) Y.representation.asModule)
  subst S
  exact ⟨w,R,hS,hR,hc,h⟩

end Langlands.AllFieldBZ.Classification.SpecialEmbedding
