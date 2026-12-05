import Langlands.Covering.KazhdanPatterson.KPMultisegmentContragredientStatement
import Langlands.Covering.KazhdanPatterson.KPMultisegmentDualRankZero
import Langlands.Covering.KazhdanPatterson.KPMultisegmentDualTransport
import Langlands.Covering.KazhdanPatterson.KPMultisegmentProductDuality
import Langlands.Covering.KazhdanPatterson.KPMultisegmentPrecedenceDuality
import Langlands.Representation.Classification.SegmentHeadDecreasingSocle
import Langlands.Representation.Classification.SegmentSocleDecreasingHead

/-! # Reduction of genuine multisegment duality to reverse products -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Classification
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (_root_.Langlands.KazhdanPatterson.determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)} {r : ℕ}

local notation "σ" => (fun s => CentralTwoCocycle.pointwiseMul (K s) (_root_.Langlands.KazhdanPatterson.determinantTwist H c))

namespace KPMultisegmentOrdering

/-- Reverse an enumeration while retaining its total degree. -/
def reverse (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r where
  length := d.length
  segments i := d.segments i.rev
  degree_sum := (Equiv.sum_comp Fin.revPerm (fun i => (d.segments i).val.degree)).trans d.degree_sum

@[simp]
theorem contragredientReverse_reverse (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) :
    d.contragredientReverse.reverse = d.contragredient := by
  cases d
  simp [reverse, contragredientReverse, contragredient, Fin.rev_rev]

/-- Identification of the relevant constituents of the products in reverse
order with the distinguished constituents of a permitted enumeration. -/
def HasReversedConstituents (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) : Prop :=
  letI := (D r).topology
  ∀ (ω : Subgroup.center (σ r).Extension →* ℂˣ)
    (P X : KPGenuineSmoothRep.{u, u} (σ r) (D r).topology ε),
    (d.reverse.IsSocleProduct ω P →
      IsIrreducibleHead P.obj.representation X.obj.representation →
      d.IsCompatible ω ∧ d.IsZelevinskySocle ω X) ∧
    (d.reverse.IsCosocleProduct ω P →
      IsIrreducibleSocle P.obj.representation X.obj.representation →
      d.IsCompatible ω ∧ d.IsLanglandsHead ω X)

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- The classified ordered constituents identify the endpoints of reverse
products once the ordered socle is a quotient of the reverse product and
the ordered head is a subrepresentation of the reverse product. -/
theorem hasReversedConstituents_of_endpoint_maps
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) (hd : d.IsPrecedenceOrdered)
    (hclass : KPMultisegmentClassificationAtRank hn hA K H c D ε r)
    (hcompat : ∀ (ω : Subgroup.center (σ r).Extension →* ℂˣ)
      (P : KPGenuineSmoothRep.{u, u} (σ r) (D r).topology ε),
      (d.reverse.IsSocleProduct ω P ∨ d.reverse.IsCosocleProduct ω P) → d.IsCompatible ω)
    (hsocle : letI := (D r).topology
      ∀ (ω : Subgroup.center (σ r).Extension →* ℂˣ)
        (P Q Z : KPGenuineSmoothRep.{u, u} (σ r) (D r).topology ε),
        d.IsSocleProduct ω P → d.reverse.IsSocleProduct ω Q →
        IsIrreducibleSocle P.obj.representation Z.obj.representation →
        ∃ f : Q.obj ⟶ Z.obj, Function.Surjective (SmoothRep.hom f))
    (hhead : letI := (D r).topology
      ∀ (ω : Subgroup.center (σ r).Extension →* ℂˣ)
        (P Q L : KPGenuineSmoothRep.{u, u} (σ r) (D r).topology ε),
        d.IsCosocleProduct ω P → d.reverse.IsCosocleProduct ω Q →
        IsIrreducibleHead P.obj.representation L.obj.representation →
        ∃ f : L.obj ⟶ Q.obj, Function.Injective (SmoothRep.hom f)) :
    d.HasReversedConstituents := by
  let _ : TopologicalSpace (σ r).Extension := (D r).topology
  obtain ⟨_, _, he, _, hend, _⟩ := hclass
  intro ω Q X
  constructor
  · intro hQ hX
    have hc := hcompat ω Q (Or.inl hQ)
    obtain ⟨P, hP⟩ := (he d ω hd hc).1
    obtain ⟨Z, hZ, _, _⟩ := (hend d ω hd).1 P hP
    obtain ⟨f, hf⟩ := hsocle ω P Q Z hP hQ hZ
    obtain ⟨e⟩ := hX.nonempty_equiv_of_quotient hZ.1 (SmoothRep.hom f) hf
    exact ⟨hc, hd, P, hP, hZ.of_targetEquiv e⟩
  · intro hQ hX
    have hc := hcompat ω Q (Or.inr hQ)
    obtain ⟨P, hP⟩ := (he d ω hd hc).2
    obtain ⟨L, hL, _, _⟩ := (hend d ω hd).2 P hP
    obtain ⟨f, hf⟩ := hhead ω P Q L hP hQ hL
    obtain ⟨e⟩ := hX.nonempty_equiv_of_subrepresentation hL.1 (SmoothRep.hom f) hf
    exact ⟨hc, hd, P, hP, hL.of_targetEquiv e⟩

end KPMultisegmentOrdering

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The segment formulas, permitted reversal of dual segments, and the
reverse-product constituent identifications imply multisegment duality. -/
theorem kpMultisegmentContragredientAtRank_of_reversed
    (hclass : KPMultisegmentClassificationAtRank hn hA K H c D ε.inverse r)
    (hsegment : ∀ Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε,
      KPSegmentContragredientFormulas hn hA K H c D ε Δ)
    (horder : ∀ d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r, d.IsPrecedenceOrdered → d.contragredientReverse.IsPrecedenceOrdered)
    (hreverse : ∀ d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε.inverse r, d.IsPrecedenceOrdered → d.HasReversedConstituents) :
    KPMultisegmentContragredientAtRank hn hA K H c D ε r := by
  by_cases hr : r = 0
  · subst r
    exact kpMultisegmentContragredient_rank_zero hn hA K H c D ε
  let _ : TopologicalSpace (σ r).Extension := (D r).topology
  let _ : IsTopologicalGroup (σ r).Extension := (D r).isTopologicalGroup
  let hG := kpCover_compactOpenCofinal (σ r) (D r)
  unfold KPMultisegmentContragredientAtRank
  dsimp only
  intro d hd
  have hdpos : 0 < d.length := by
    by_contra! h
    have hz : d.length = 0 := by omega
    have hempty : IsEmpty (Fin d.length) := Fin.isEmpty_iff.mpr hz
    have hsum : ∑ i, (d.segments i).val.degree = 0 := Finset.sum_of_isEmpty _
    exact hr (d.degree_sum.symm.trans hsum)
  let dv := d.contragredientReverse
  have hdv := horder d hd
  have hrel : d.multisegment.IsContragredient dv.multisegment := by
    simpa only [dv, KPMultisegmentOrdering.contragredientReverse_multisegment] using
      d.isContragredient_contragredient
  refine ⟨⟨dv, hrel, hdv⟩, ?_⟩
  intro d' hd' ω
  have hs : dv.multisegment.SameSegments d'.multisegment := by
    simpa only [dv, KPMultisegmentOrdering.contragredientReverse_multisegment] using
      d.sameSegments_contragredient_of_isContragredient hd'.1
  have hc := (hclass.2.1 dv d' ω⁻¹ hs.isWeaklyEquivalent).mp
  refine ⟨d.isCompatible_iff_of_isContragredient ω hclass.2.1 hd'.1, ?_, ?_⟩
  · intro Z hZ
    obtain ⟨_, Q, hQ, hZ⟩ := hZ
    obtain ⟨hQv, hQa⟩ := hQ.contragredient_of_pos hdpos (fun i => hsegment (d.segments i))
    have hp : dv.reverse.IsSocleProduct ω⁻¹ Q.contragredient := by simpa only [dv,
      KPMultisegmentOrdering.contragredientReverse_reverse] using hQv
    obtain ⟨hcomp, hZ'⟩ := (hreverse dv hdv ω⁻¹ Q.contragredient Z.contragredient).1 hp
      (hZ.admissible_contragredient hG hQa)
    exact KPMultisegmentOrdering.IsZelevinskySocle.of_sameSegments hclass hd'.2 (hc hcomp) hs hZ'
  · intro L hL
    obtain ⟨_, Q, hQ, hL⟩ := hL
    obtain ⟨hQv, hQa⟩ := hQ.contragredient_of_pos hdpos (fun i => hsegment (d.segments i))
    have hp : dv.reverse.IsCosocleProduct ω⁻¹ Q.contragredient := by simpa only [dv,
      KPMultisegmentOrdering.contragredientReverse_reverse] using hQv
    obtain ⟨hcomp, hL'⟩ := (hreverse dv hdv ω⁻¹ Q.contragredient L.contragredient).2 hp
      (hL.admissible_contragredient hG hQa)
    exact KPMultisegmentOrdering.IsLanglandsHead.of_sameSegments hclass hd'.2 (hc hcomp) hs hL'

/-- Uniqueness of the reducibility exponents for the inverse coefficient
character supplies the permitted reversal of dual orderings in the preceding
reduction. -/
theorem kpMultisegmentContragredientAtRank_of_unique_of_reversed
    (hclass : KPMultisegmentClassificationAtRank hn hA K H c D ε.inverse r)
    (hunique : KPReducibilityExponentUnique hn hA K H c D ε.inverse)
    (hsegment : ∀ Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε,
      KPSegmentContragredientFormulas hn hA K H c D ε Δ)
    (hreverse : ∀ d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε.inverse r, d.IsPrecedenceOrdered → d.HasReversedConstituents) :
    KPMultisegmentContragredientAtRank hn hA K H c D ε r :=
  kpMultisegmentContragredientAtRank_of_reversed hclass hsegment
    (fun _ hd => hd.contragredientReverse hunique) hreverse

end Langlands.KazhdanPatterson
