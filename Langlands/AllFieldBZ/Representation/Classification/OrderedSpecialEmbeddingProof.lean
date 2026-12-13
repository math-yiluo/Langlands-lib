import Langlands.AllFieldBZ.Representation.Classification.OrderedSpecialEmbeddingStatement
import Langlands.AllFieldBZ.Representation.Classification.SpecialEmbeddingParameters

/-! Count ordered products at fixed cuspidal support by means of ordinary socle parameters. -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Langlands.AllFieldBZ.Classification

open Langlands.GeneralLinear _root_.CategoryTheory LocalFieldPackage.TopologicalData
open Langlands.Classification (IsIrreducibleSubrepresentation)
open Langlands.AllFieldBZ.Classification.SegmentProductCuspidalEmbedding (embedsCuspidal_induced)

universe uF uV
variable {F : LocalFieldPackage.{uF}} {T : F.TopologicalData} {n : ℕ}

namespace SpecialEmbedding

/-- An irreducible subrepresentation of an ordered product of heads, recorded
by its ordinary socle parameter. -/
private def Matches (n : ℕ) (a b : Multisegment.{max uF uV,uF} T) : Prop :=
  letI := T.topology
  ∃ (d e : T.SegmentProductDatum.{max uF uV,uF} n)
    (π : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear n F.Carrier)),
    d.multisegment = a ∧ Heads d ∧ Ordered d ∧
    IsIrreducibleSubrepresentation d.induced.representation π.representation ∧
    e.multisegment = b ∧ e.IsZelevinskySocle π

private theorem total (hn : 0 < n) (s : Multiset (CuspidalDatum.{max uF uV,uF} T))
    (hs : (s.map CuspidalDatum.rank).sum = n) (a : Fiber s) :
    ∃ b : Fiber s, Matches n a.val b.val := by
  let := T.topology
  have ha : a.val.degree = n := by
    rw [← Multisegment.sum_rank_cuspidalContent, a.property, hs]
  obtain ⟨d,hda,hd,ho⟩ := order_heads a.val ha
  have : Nontrivial d.induced := heads_nontrivial hn d hd
  obtain ⟨π,hπ,hc⟩ := (headSupport d hd).exists_irreducible hn
  obtain ⟨b,_,e,heb,he⟩ := multisegmentSocleExhaustion.{uF,uV} F T n π hπ.1
  have hb : b.cuspidalContent = s := by
    obtain ⟨_,i,hi,_⟩ := he.2.2
    have he' := (embedsCuspidal_induced e he.2.1).of_injective (SmoothRep.ofHom i) hi
    rw [← heb, ← a.property, ← hda]
    exact glSupercuspidalSupportUniqueness.{max uF uV,uF} F T n hn π hπ.1 _ _
      (he'.isSupercuspidalSupport hπ.1) (hc.isSupercuspidalSupport hπ.1)
  exact ⟨⟨b,hb⟩, d,e,π,hda,hd,ho,hπ,heb,he⟩

private theorem transport_sub {d : T.SegmentProductDatum.{max uF uV,uF} n}
    {π σ : letI := T.topology; SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear n F.Carrier)}
    (hπ : letI := T.topology; π.IsIrreducible)
    (e : letI := T.topology; π ≅ σ)
    (h : letI := T.topology; IsIrreducibleSubrepresentation d.induced.representation σ.representation) :
    letI := T.topology; IsIrreducibleSubrepresentation d.induced.representation π.representation := by
  let := T.topology
  obtain ⟨_,i,hi⟩ := h
  exact ⟨hπ,i.comp (SmoothRep.hom e.hom),hi.comp (SmoothRep.hom_hom_injective e)⟩

private theorem left_unique (hn : 0 < n) {a a' b : Multisegment.{max uF uV,uF} T}
    (h : Matches n a b) (h' : Matches n a' b) : a = a' := by
  let := T.topology
  obtain ⟨d,e,π,ha,hd,ho,hπ,hb,he⟩ := h
  obtain ⟨d',e',σ,ha',hd',ho',hσ,hb',he'⟩ := h'
  obtain ⟨E⟩ := socle_iso he he' (hb.trans hb'.symm)
  have hπ' := transport_sub (d := d') hπ.1 E hσ
  rw [← ha, ← ha']
  exact rigid ho ho' (shuffle hn d d' hd hd' π hπ hπ') (shuffle hn d' d hd' hd π hπ' hπ)

/-- An injective self-map on the finite set of parameters misses no ordinary socle. -/
theorem exists_product (hn : 0 < n)
    (π : letI := T.topology; SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear n F.Carrier))
    (hπ : letI := T.topology; π.IsIrreducible) :
    letI := T.topology
    ∃ d : T.SegmentProductDatum.{max uF uV,uF} n, Heads d ∧ Ordered d ∧
      IsIrreducibleSubrepresentation d.induced.representation π.representation := by
  let := T.topology
  obtain ⟨b,hb,e,heb,he⟩ := multisegmentSocleExhaustion.{uF,uV} F T n π hπ
  let s := b.cuspidalContent
  have hs : (s.map CuspidalDatum.rank).sum = n := b.sum_rank_cuspidalContent.trans hb
  choose f hf using total hn s hs
  have hinj : Function.Injective f := by
    intro a a' h
    apply Subtype.ext
    apply left_unique hn (hf a)
    rw [h]
    exact hf a'
  have : Finite (Fiber s) := finite_fiber s
  obtain ⟨a,ha⟩ := Finite.surjective_of_injective hinj (⟨b,rfl⟩ : Fiber s)
  obtain ⟨d,e',σ,_,hd,ho,hσ,he'b,he'⟩ := hf a
  have heq : e'.multisegment = b := he'b.trans (congrArg Subtype.val ha)
  obtain ⟨E⟩ := socle_iso he he' (heb.trans heq.symm)
  exact ⟨d,hd,ho,transport_sub (d := d) hπ E hσ⟩

end SpecialEmbedding

open SpecialEmbedding

/-- Every irreducible of positive rank embeds into a product of segment heads
ordered by weakly increasing real exponent. -/
theorem orderedSpecialEmbedding (F : LocalFieldPackage.{uF}) (T : F.TopologicalData) :
    OrderedSpecialEmbeddingStatement.{uF,uV} F T := by
  let := T.topology
  intro n hn π hπ
  obtain ⟨d,hd,ho,h⟩ := exists_product.{uF,uV} (T := T) hn π hπ
  choose ω hω hmean using fun j => head_char (d.segments j) (d.blocks j) (hd j)
  refine ⟨d,ω,hd,hω,?_,h⟩
  intro i j hij
  exact (hmean j).le.trans ((ho hij).trans (hmean i).ge)

end Langlands.AllFieldBZ.Classification
