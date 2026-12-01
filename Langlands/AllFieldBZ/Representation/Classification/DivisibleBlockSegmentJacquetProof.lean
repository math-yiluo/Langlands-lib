import Langlands.AllFieldBZ.Representation.Classification.DivisibleBlockSegmentInduction
import Langlands.AllFieldBZ.Representation.Classification.DivisibleBlockSegmentJacquetDetection
import Langlands.AllFieldBZ.Representation.Classification.DivisibleBlockSegmentJacquetStatement
import Langlands.AllFieldBZ.Representation.Classification.SegmentFullJacquetProof
import Langlands.AllFieldBZ.Representation.Classification.SegmentHeadExistenceProof
import Langlands.AllFieldBZ.Representation.Classification.SegmentOppositeEndpointsProof
import Langlands.AllFieldBZ.Representation.Classification.SegmentSocleExistenceProof
import Langlands.AllFieldBZ.Representation.CuspidalSupport.CuspidalEmbeddingProof
import Langlands.AllFieldBZ.Representation.CuspidalSupport.CuspidalTensorProof
import Langlands.AllFieldBZ.Representation.CuspidalSupport.InducedJacquetEvaluation
import Langlands.AllFieldBZ.Representation.Derivative.ProductVanishing

/-! Normalized Jacquet restriction to consecutive divisible blocks. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

namespace Langlands.AllFieldBZ.Classification

open CategoryTheory Langlands.GeneralLinear LocalFieldPackage.TopologicalData
open Langlands.Classification (IsIrreducibleSocle)
open Langlands.Classification.SegmentSocleJacquetReduction
  (exists_mem_range_of_isIrreducibleSocle exists_lift_of_mem_range nontrivial_of_isIrreducible)

universe uF uV

namespace DivisibleBlockSegmentJacquet

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)

private abbrev Endpoint (decreasing : Bool) (Δ : Segment.{uV, uF} T)
    (π : letI := T.topology
      SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier)) : Prop :=
  if decreasing then T.IsSegmentHead Δ π else T.IsSegmentSocle Δ π

private theorem exists_endpoint (decreasing : Bool)
    (hS : SegmentSocleExistenceStatement.{uF,uV} F T)
    (hH : SegmentHeadExistenceStatement.{uF,uV} F T) (Δ : Segment.{uV,uF} T) :
    letI := T.topology
    ∃ π, Endpoint T decreasing Δ π := by
  cases decreasing
  · exact hS Δ
  · exact hH Δ

private theorem ordered_embedding (decreasing : Bool)
    (hOpp : SegmentOppositeEndpointsStatement.{uF,uV} F T)
    (Δ : Segment.{uV,uF} T)
    (A : letI := T.topology; SupercuspidalRep.{uF,uV} (F := F.Carrier) (n := Δ.rank))
    (hA : Δ.base.IsRepresentedBy A)
    (π : letI := T.topology
      SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier))
    (hπ : Endpoint T decreasing Δ π) :
    letI := T.topology
    π.IsIrreducible ∧
      ∃ j : π ⟶ orderedSegmentInduced T decreasing Δ A,
        Function.Injective (SmoothRep.hom j) := by
  let := T.topology
  cases decreasing with
  | false =>
    obtain ⟨A', hA', hi, j, hj, -⟩ := hπ
    let e := SmoothRep.equivOfIso (T.segmentInducedIsoOfRepresented Δ hA' hA)
    exact ⟨hi, SmoothRep.ofHom (e.toIntertwiningMap.comp j), e.injective.comp hj⟩
  | true =>
    obtain ⟨hi, j, hj, -⟩ := (hOpp Δ A hA π).2.mp hπ
    exact ⟨hi, SmoothRep.ofHom j, hj⟩

private theorem exists_ordered_socle (decreasing : Bool)
    (hOpp : SegmentOppositeEndpointsStatement.{uF,uV} F T)
    (Δ : Segment.{uV,uF} T)
    (π : letI := T.topology
      SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier))
    (hπ : Endpoint T decreasing Δ π) :
    letI := T.topology
    ∃ (A : SupercuspidalRep.{uF,uV} (F := F.Carrier) (n := Δ.rank)),
      Δ.base.IsRepresentedBy A ∧
      IsIrreducibleSocle (orderedSegmentInduced T decreasing Δ A).representation
        π.representation := by
  let := T.topology
  cases decreasing with
  | false => exact hπ
  | true =>
    have hπ' : T.IsSegmentHead Δ π := hπ
    obtain ⟨A, hA, -⟩ := hπ'
    exact ⟨A, hA, (hOpp Δ A hA π).2.mp hπ⟩

private theorem full_jacquet_irreducible (decreasing : Bool)
    (hFull : SegmentFullJacquetStatement.{uF,uV} F T) (Δ : Segment.{uV,uF} T)
    (π : letI := T.topology
      SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier))
    (hπ : Endpoint T decreasing Δ π) :
    letI := T.topology
    ((T.normalizedJacquetFunctor (BlockShape.uniform Δ.length Δ.rank Δ.rank_pos)).obj
      π).IsIrreducible := by
  let := T.topology
  let B := BlockShape.uniform Δ.length Δ.rank Δ.rank_pos
  cases decreasing with
  | false =>
    obtain ⟨A, hA, hi, j, hj, -⟩ := hπ
    obtain ⟨e⟩ := (hFull Δ A π hA).1 ⟨hi, j, hj⟩
    exact (CentralEigenspaceSplitting.isIrreducible_iff_of_equiv e).mpr
      (CuspidalSupport.glCuspidalTensor F T Δ.degree Δ.degree_pos B (T.segmentFactor Δ A)).1
  | true =>
    obtain ⟨A, hA, hi, q, hq, -⟩ := hπ
    obtain ⟨e⟩ := (hFull Δ A π hA).2 ⟨hi, q, hq⟩
    exact (CentralEigenspaceSplitting.isIrreducible_iff_of_equiv e).mpr
      (CuspidalSupport.glCuspidalTensor F T Δ.degree Δ.degree_pos B
        (fun i => T.segmentFactor Δ A i.rev)).1

private theorem irreducible_tensor {n : ℕ} (C : BlockShape n)
    (σ : letI := T.topology
      ∀ i, SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear (C.size i) F.Carrier))
    (hi : letI := T.topology; ∀ i, (σ i).IsIrreducible) :
    letI := T.topology
    (FiniteTensor.externalSmoothObject σ).IsIrreducible := by
  let := T.topology
  let := hi
  exact FiniteTensor.isIrreducible_external (fun i => (σ i).representation) (fun i φ =>
    have hadm := (CuspidalSupport.cuspidalEmbedding F T (C.size i) (σ i) (hi i)).1
    (admissibleSchur_scalarEndomorphism (σ i).representation hadm (hi i) φ).exists)

private theorem jacquet_surjection_of_product_embedding {n : ℕ} (hn : 0 < n) (C : BlockShape n)
    (π : letI := T.topology; SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear n F.Carrier))
    (P : letI := T.topology; SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear n F.Carrier))
    (hs : letI := T.topology; IsIrreducibleSocle P.representation π.representation)
    (hlen : letI := T.topology;
      IsFiniteLength (MonoidAlgebra ℂ (GeneralLinear n F.Carrier)) P.representation.asModule)
    (σ : letI := T.topology
      ∀ i, SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear (C.size i) F.Carrier))
    (hi : letI := T.topology; ∀ i, (σ i).IsIrreducible)
    (J : letI := T.topology; (T.normalizedProductInductionFunctor C).obj σ ⟶ P)
    (hJ : letI := T.topology; Function.Injective (SmoothRep.hom J)) :
    letI := T.topology
    let X := FiniteTensor.externalSmoothObject σ
    ∃ g : (T.normalizedJacquetFunctor C).obj π ⟶ X,
      Function.Surjective (SmoothRep.hom g) ∧ Nontrivial X := by
  let := T.topology
  have hb : 0 < C.length := by
    by_contra! hz
    have he : C.length = 0 := Nat.eq_zero_of_le_zero hz
    have : IsEmpty (Fin C.length) := ⟨fun i => Fin.elim0 (Fin.cast he i)⟩
    exact hn.ne' (C.sum_eq.symm.trans (Finset.sum_of_isEmpty _))
  have hp := Derivative.ProductVanishing.nontrivial_normalizedProduct T C σ
    (fun i => nontrivial_of_isIrreducible (σ i).representation (hi i)) ⟨0, hb⟩
  obtain ⟨j, hj, hjrange⟩ := exists_mem_range_of_isIrreducibleSocle hs hlen hp
    (SmoothRep.hom J) hJ
  obtain ⟨ψ, hψ⟩ := exists_lift_of_mem_range (SmoothRep.hom J) hJ j hjrange
  have hψ0 : ψ ≠ 0 := by
    intro hz
    have := nontrivial_of_isIrreducible π.representation hs.1
    obtain ⟨x, hx⟩ := exists_ne (0 : π)
    apply hx
    apply hj
    rw [← hψ x, hz]
    change SmoothRep.hom J 0 = j 0
    exact (map_zero _).trans (map_zero _).symm
  let X := FiniteTensor.externalSmoothObject σ
  obtain ⟨g, hg⟩ := CuspidalSupport.exists_ne_zero_normalizedJacquet_hom T C
    (σ := X.representation) ψ hψ0
  let hX : X.representation.IsIrreducible := irreducible_tensor T C σ hi
  exact ⟨SmoothRep.ofHom g,
    (Representation.IsIrreducible.surjective_or_eq_zero g).resolve_right hg,
    nontrivial_of_isIrreducible X.representation hX⟩

private theorem ordered_induced_finiteLength (decreasing : Bool) (Δ : Segment.{uV,uF} T)
    (A : letI := T.topology; SupercuspidalRep.{uF,uV} (F := F.Carrier) (n := Δ.rank)) :
    letI := T.topology
    IsFiniteLength (MonoidAlgebra ℂ (GeneralLinear Δ.degree F.Carrier))
      (orderedSegmentInduced T decreasing Δ A).representation.asModule := by
  cases decreasing
  · exact T.segmentInduced_finiteLength Δ A
  · exact T.segmentInducedDown_finiteLength Δ A

private theorem jacquet_map_injective_of_ordered_socle (decreasing : Bool)
    (Δ : Segment.{uV,uF} T)
    (A : letI := T.topology; SupercuspidalRep.{uF,uV} (F := F.Carrier) (n := Δ.rank))
    (π : letI := T.topology
      SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier))
    (hs : letI := T.topology
      IsIrreducibleSocle (orderedSegmentInduced T decreasing Δ A).representation π.representation)
    (hfull : letI := T.topology
      ((T.normalizedJacquetFunctor (BlockShape.uniform Δ.length Δ.rank Δ.rank_pos)).obj
        π).IsIrreducible)
    (C : BlockShape Δ.degree)
    (X : letI := T.topology; SmoothRep.{0,uF,max uF uV} ℂ (C.Levi F.Carrier))
    (g : letI := T.topology; (T.normalizedJacquetFunctor C).obj π ⟶ X)
    (hg : letI := T.topology; Function.Surjective (SmoothRep.hom g)) (hX : Nontrivial X) :
    letI := T.topology
    Function.Injective (SmoothRep.hom g) := by
  let := T.topology
  let B := BlockShape.uniform Δ.length Δ.rank Δ.rank_pos
  let D (i : Fin B.length) := T.segmentFactor Δ A (if decreasing then i.rev else i)
  let ρ := FiniteTensor.externalSmoothObject (fun i : Fin B.length => (D i).obj)
  have heq : orderedSegmentInduced T decreasing Δ A =
      (T.normalizedParabolicInductionFunctor B).obj ρ := by
    cases decreasing <;> rfl
  obtain ⟨-, j, hj, -⟩ := hs
  let j' := SmoothRep.ofHom j ≫ eqToHom heq
  have hj' : Function.Injective (SmoothRep.hom j') := by
    change Function.Injective (SmoothRep.hom (SmoothRep.ofHom j ≫ eqToHom heq))
    rw [SmoothRep.hom_comp]
    exact (SmoothRep.equivOfIso (eqToIso heq)).injective.comp hj
  have hcuspidal := (CuspidalSupport.glCuspidalTensor F T Δ.degree Δ.degree_pos B D).2.2
  exact jacquet_map_injective T Δ.rank_pos
    (CuspidalSupport.nonassociatedJacquetSubquotients F T Δ.degree) ρ hcuspidal π j' hj'
    (fun B' e => e.symm ▸ hfull) C X g hg hX

private theorem rankCast_embedding {a b : ℕ} (h : a = b)
    {Y Z : letI := T.topology
      SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear a F.Carrier)}
    (hj : letI := T.topology; Y.IsIrreducible ∧
      ∃ j : Y ⟶ Z, Function.Injective (SmoothRep.hom j)) :
    letI := T.topology
    let Y' : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear b F.Carrier) := h ▸ Y
    let Z' : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear b F.Carrier) := h ▸ Z
    Y'.IsIrreducible ∧ ∃ j : Y' ⟶ Z', Function.Injective (SmoothRep.hom j) := by
  subst b
  exact hj

private theorem subsegment_tensor (decreasing : Bool)
    (hS : SegmentSocleExistenceStatement.{uF,uV} F T)
    (hH : SegmentHeadExistenceStatement.{uF,uV} F T)
    (hOpp : SegmentOppositeEndpointsStatement.{uF,uV} F T)
    (hFull : SegmentFullJacquetStatement.{uF,uV} F T)
    (Δ : Segment.{uV,uF} T)
    (π : letI := T.topology
      SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier))
    (hπ : Endpoint T decreasing Δ π) (C : BlockShape Δ.degree)
    (hdiv : ∀ i, Δ.rank ∣ C.size i) :
    letI := T.topology
    let Γ := subsegment T decreasing Δ C hdiv
    let hdeg := subsegment_degree T decreasing Δ C hdiv
    ∃ σ : ∀ i, SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear (C.size i) F.Carrier),
      (∀ i, Endpoint T decreasing (Γ i) ((hdeg i).symm ▸ σ i)) ∧
      Nonempty (((T.normalizedJacquetFunctor C).obj π).representation.Equiv
        (FiniteTensor.externalSmoothObject σ).representation) := by
  let := T.topology
  let Γ := subsegment T decreasing Δ C hdiv
  let hdeg := subsegment_degree T decreasing Δ C hdiv
  obtain ⟨A, hA, hs⟩ := exists_ordered_socle T decreasing hOpp Δ π hπ
  choose τ hτ using fun i => exists_endpoint T decreasing hS hH (Γ i)
  let AΓ := subsegmentRepresentative T decreasing Δ C hdiv A
  have hAΓ (i : Fin C.length) := subsegmentRepresentative_isRepresentedBy T decreasing Δ C hdiv hA i
  let σ (i : Fin C.length) : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear (C.size i) F.Carrier) :=
    hdeg i ▸ τ i
  let P (i : Fin C.length) : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear (C.size i) F.Carrier) :=
    hdeg i ▸ orderedSegmentInduced T decreasing (Γ i) (AΓ i)
  have hf (i : Fin C.length) :
      (σ i).IsIrreducible ∧ ∃ j : σ i ⟶ P i, Function.Injective (SmoothRep.hom j) :=
    rankCast_embedding T (hdeg i) (ordered_embedding T decreasing hOpp (Γ i)
      (AΓ i) (hAΓ i) (τ i) (hτ i))
  choose j hj using fun i => (hf i).2
  obtain ⟨e⟩ := nonempty_segmentInduced_iso_subsegments T decreasing Δ C hdiv A
  let J := (T.normalizedProductInductionFunctor C).map j ≫ e.inv
  have hJ : Function.Injective (SmoothRep.hom J) := by
    change Function.Injective (SmoothRep.hom ((T.normalizedProductInductionFunctor C).map j ≫ e.inv))
    rw [SmoothRep.hom_comp]
    exact (SmoothRep.equivOfIso e.symm).injective.comp
      (SegmentEdge.productInduction_map_injective T C j hj)
  obtain ⟨g, hg, hX⟩ := jacquet_surjection_of_product_embedding T Δ.degree_pos C π
    (orderedSegmentInduced T decreasing Δ A) hs (ordered_induced_finiteLength T decreasing Δ A)
    σ (fun i => (hf i).1) J hJ
  have hgi := jacquet_map_injective_of_ordered_socle T decreasing Δ A π hs
    (full_jacquet_irreducible T decreasing hFull Δ π hπ) C _ g hg hX
  refine ⟨σ, fun i => ?_, ⟨(SmoothRep.hom g).ofBijective ⟨hgi, hg⟩⟩⟩
  have hcast {a b : ℕ} (h : a = b)
      (W : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear a F.Carrier)) :
      h.symm ▸ (h ▸ W) = W := by subst b; rfl
  exact (hcast (hdeg i) (τ i)).symm ▸ hτ i

end DivisibleBlockSegmentJacquet

/-- The divisible-block formulas follow from the segment endpoints and
their normalized full equal-block Jacquet modules. -/
theorem divisibleBlockSegmentJacquet_of_full {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)
    (hS : SegmentSocleExistenceStatement.{uF,uV} F T)
    (hH : SegmentHeadExistenceStatement.{uF,uV} F T)
    (hOpp : SegmentOppositeEndpointsStatement.{uF,uV} F T)
    (hFull : SegmentFullJacquetStatement.{uF,uV} F T) :
    DivisibleBlockSegmentJacquetStatement.{uF,uV} F T := by
  let := T.topology
  intro Δ π C hdiv count start H
  constructor
  · intro hπ
    obtain ⟨σ, hσ, e⟩ := DivisibleBlockSegmentJacquet.subsegment_tensor T false
      hS hH hOpp hFull Δ π hπ C hdiv
    exact ⟨DivisibleBlockSegmentJacquet.subsegment T false Δ C hdiv,
      DivisibleBlockSegmentJacquet.subsegment_degree T false Δ C hdiv,
      σ, fun i => ⟨rfl, rfl, hσ i⟩, e⟩
  · intro hπ
    obtain ⟨σ, hσ, e⟩ := DivisibleBlockSegmentJacquet.subsegment_tensor T true
      hS hH hOpp hFull Δ π hπ C hdiv
    exact ⟨DivisibleBlockSegmentJacquet.subsegment T true Δ C hdiv,
      DivisibleBlockSegmentJacquet.subsegment_degree T true Δ C hdiv,
      σ, fun i => ⟨rfl, rfl, hσ i⟩, e⟩

/-- Normalized upper Jacquet restriction to divisible blocks for both segment endpoints. -/
theorem divisibleBlockSegmentJacquet (F : LocalFieldPackage.{uF}) (T : F.TopologicalData) :
    DivisibleBlockSegmentJacquetStatement.{uF,uV} F T :=
  divisibleBlockSegmentJacquet_of_full T (segmentSocleExistence T) (segmentHeadExistence T)
    (segmentOppositeEndpoints T) (segmentFullJacquet F T)

end Langlands.AllFieldBZ.Classification
