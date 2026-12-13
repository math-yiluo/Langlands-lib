import Langlands.AllFieldBZ.Representation.Classification.SpecialEmbeddingTensor
import Langlands.AllFieldBZ.Representation.Classification.SupercuspidalSupportUniquenessProof
import Langlands.Representation.Classification.SegmentHeadSupportGeneric

/-! A common subrepresentation forces a shuffle of the descending words. -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Langlands.AllFieldBZ.Classification.SpecialEmbedding

open Langlands.GeneralLinear Langlands.Geometric Langlands.CuspidalSupport _root_.CategoryTheory
open LocalFieldPackage.TopologicalData
open Langlands.AllFieldBZ.Classification.SegmentProductCuspidalEmbedding (memberRefinement)
open Langlands.Classification (IsIrreducibleSubrepresentation)

universe uF uV

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)

section Jacquet

variable {n : ℕ} (B : BlockShape n) {V W X : Type*}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]

/-- An injective intertwiner with smooth target induces an injective normalized Jacquet map. -/
private theorem normalizedJacquetMap_injective
    {ρ : Representation ℂ (GeneralLinear n F.Carrier) V}
    {σ : Representation ℂ (GeneralLinear n F.Carrier) W}
    (i : ρ.IntertwiningMap σ)
    (hσ : letI := T.topology
      IsSmooth σ) (hi : Function.Injective i) :
    Function.Injective (T.normalizedJacquetMap B i) := by
  let Q := LinearMap.range i.toLinearMap
  have hQ : ∀ g, Q ≤ Q.comap (σ g) := by
    rintro g _ ⟨x, rfl⟩
    exact ⟨ρ g x, LinearMap.congr_fun (i.isIntertwining' g) x⟩
  let q : σ.IntertwiningMap (σ.quotient Q hQ) :=
    ⟨Q.mkQ, fun g => (Submodule.mapQ_mkQ Q Q (σ g) (h := hQ g)).symm⟩
  exact (T.normalizedJacquetMap_exact B i q hσ hi (Submodule.mkQ_surjective Q)
    (Submodule.ker_mkQ Q).symm).1

end Jacquet

variable {T} {n : ℕ}
private theorem jacquetSubquotient (C : BlockShape n)
    (π X : letI := T.topology; SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear n F.Carrier))
    (Y : letI := T.topology; SmoothRep.{0,uF,max uF uV} ℂ (C.Levi F.Carrier))
    (hi : letI := T.topology; Y.IsIrreducible)
    (hπ : letI := T.topology; IsIrreducibleSubrepresentation X.representation π.representation)
    (j : letI := T.topology; π ⟶ (T.normalizedParabolicInductionFunctor C).obj Y)
    (hj : letI := T.topology; Function.Injective (SmoothRep.hom j)) :
    letI := T.topology
    SmoothRep.IsSubquotient Y ((T.normalizedJacquetFunctor C).obj X) := by
  let := T.topology
  obtain ⟨hirr,i,hi'⟩ := hπ
  have hj0 : SmoothRep.hom j ≠ 0 := by
    intro h0
    obtain ⟨v, hv⟩ := CentralEigenspaceSplitting.exists_ne_zero_of_isIrreducible hirr
    apply hv
    apply hj
    rw [map_zero, h0]
    rfl
  obtain ⟨f, hf⟩ := AllFieldBZ.CuspidalSupport.exists_ne_zero_normalizedJacquet_hom.{uF,max uF uV,max uF uV}
    T C (X := π.representation) (σ := Y.representation) (SmoothRep.hom j) hj0
  let : Y.representation.IsIrreducible := hi
  have hf' := (Representation.IsIrreducible.surjective_or_eq_zero f).resolve_right hf
  apply Langlands.Classification.SegmentHeadSupport.isSubquotient_trans
    (B := (T.normalizedJacquetFunctor C).obj π)
  · exact SmoothRep.IsQuotient.isSubquotient ⟨SmoothRep.ofHom f,hf'⟩
  · exact SmoothRep.IsSubrepresentation.isSubquotient ⟨SmoothRep.ofHom (T.normalizedJacquetMap C i),
      normalizedJacquetMap_injective T C i X.isSmooth hi'⟩

private theorem blockMono {B C : BlockShape n} (S : BlockRefinement B) (R : BlockRefinement C)
    (w : MinimalRepresentatives B (C.flatten R))
    (hc : ConjugatesLevi (F := F.Carrier) (B.flatten S) (C.flatten R) w.val)
    (j : Fin B.length) :
    Monotone (fun k : Fin (S j).length => ((C.flattenBlockEquiv R).symm
      (blockMap (B.flatten S) (C.flatten R) w.val (B.flattenBlockEquiv S ⟨j,k⟩))).1) := by
  have aux (k : Fin (S j).length) :
      blockIndex (C.flatten R) (w.val (B.index j ((S j).index k ⟨0,(S j).positive k⟩))) =
        blockMap (B.flatten S) (C.flatten R) w.val (B.flattenBlockEquiv S ⟨j,k⟩) := by
    rw [B.index_index_eq_flatten S ⟨j,k⟩, blockIndex_image hc]
  intro k l h
  rcases h.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hle := blockIndex_monotone (C.flatten R) ((w.property.1 j
    ((S j).index_lt_index_of_block_lt hlt ⟨0,(S j).positive k⟩ ⟨0,(S j).positive l⟩)).le)
  rw [aux, aux] at hle
  by_contra! hgt
  have hlt' := (C.flattenBlockEquiv_lt_iff R _ _).mpr (Or.inl hgt)
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at hlt'
  exact hlt'.not_ge hle

/-- The positions record both the segment and the member in descending order. -/
abbrev Pos (d : T.SegmentProductDatum.{uV,uF} n) :=
  (j : Fin d.length) × Fin (d.segments j).length

def Shuffle (d e : T.SegmentProductDatum.{uV,uF} n) : Prop :=
  ∃ f : Pos d ≃ Pos e,
    (∀ p, down (d.segments p.1) p.2 = down (e.segments (f p).1) (f p).2) ∧
    ∀ j, Monotone (fun k => (f ⟨j,k⟩).1)

theorem shuffle (hn : 0 < n) (d e : T.SegmentProductDatum.{max uF uV,uF} n)
    (hd : Heads d) (he : Heads e)
    (π : letI := T.topology; SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear n F.Carrier))
    (hπ : letI := T.topology; IsIrreducibleSubrepresentation d.induced.representation π.representation)
    (hπ' : letI := T.topology; IsIrreducibleSubrepresentation e.induced.representation π.representation) :
    Shuffle d e := by
  let := T.topology
  obtain ⟨hirr,i,hi⟩ := hπ
  obtain ⟨_,i',hi'⟩ := hπ'
  have hs := glSupercuspidalSupportUniqueness.{max uF uV,uF} F T n hn π hirr _ _
    (((headSupport d hd).of_injective (SmoothRep.ofHom i) hi).isSupercuspidalSupport hirr)
    (((headSupport e he).of_injective (SmoothRep.ofHom i') hi').isSupercuspidalSupport hirr)
  let C := e.shape.flatten (memberRefinement e)
  have hl : C.length = (d.shape.flatten (memberRefinement d)).length := by
    rw [← memberFamily_content d, ← memberFamily_content e] at hs
    simpa only [Multiset.coe_card,List.length_ofFn] using congrArg Multiset.card hs.symm
  have he' := he
  choose A hA _ using he'
  let Y := FiniteTensor.externalSmoothObject (fun k => (memberRepresentatives e A k).obj)
  have hy := Langlands.AllFieldBZ.CuspidalSupport.glCuspidalTensor.{max uF uV,uF}
    F T n hn C (memberRepresentatives e A)
  obtain ⟨j,hj⟩ := wordEmbedding e he A hA
  have hsub := jacquetSubquotient (T := T) C π d.induced Y hy.1 ⟨hirr,i,hi⟩
    (SmoothRep.ofHom i' ≫ j) (hj.comp hi')
  obtain ⟨w,hc,D,hD,⟨E⟩⟩ := identify hn d hd C hl Y hy.1 hy.2.2 hsub
  have hk := classes (memberFamily d) (memberFamily e) (memberFamily_sum d) (memberFamily_sum e)
    (memberRepresentatives d D) (memberRepresentatives e A) (memberRepresentatives_represent d D hD)
    (memberRepresentatives_represent e A hA) w.val hc E
  let f := d.shape.flattenBlockEquiv (memberRefinement d)
  let g := e.shape.flattenBlockEquiv (memberRefinement e)
  let b := Equiv.ofBijective _ (blockImage_bijective hc)
  refine ⟨(f.trans b).trans g.symm, ?_, blockMono (memberRefinement d) (memberRefinement e) w hc⟩
  intro p
  refine Eq.trans ?_ (hk (f p))
  change _ = down (d.segments (f.symm (f p)).1) (f.symm (f p)).2
  rw [Equiv.symm_apply_apply]

end Langlands.AllFieldBZ.Classification.SpecialEmbedding
