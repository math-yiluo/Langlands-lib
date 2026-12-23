import Langlands.Endoscopy.CoTempered.MixedTemperedLabels
import Langlands.Endoscopy.TwistedAubert.ColumnTerminal
import Langlands.Representation.Classification.TadicSupportIdentification
import Langlands.Representation.Classification.SegmentHeadProductFiniteness

/-! # Ordered columns on the standard module of a swapped tempered row -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedOperators
open _root_.CategoryTheory GeneralLinear Whittaker RankinSelberg
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.LocalKind
open Langlands.Endoscopy.Classification Langlands.Classification
open Langlands.Weil.Local Langlands.LocalFactor CommonClosure
open PadicField.TopologicalData TwistedAubert TwistedAubert.GLComplex
open Langlands.Classification.SegmentCenter
universe u t l
set_option maxHeartbeats 2000000
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {n : ℕ}

section Order
variable {K : PadicField.{u} p} {T : K.TopologicalData}

/-- A precedence order of the singleton segments in the cuspidal content of `M`.
The list retains all occurrences, including repeated factors. -/
structure ColumnOrder (M : T.Multisegment.{max u l,u}) (n : ℕ) where
  k : ℕ
  ρ : Fin k → T.CuspidalDatum.{max u l,u}
  sum : ∑ i, (ρ i).rank = n
  content : (List.ofFn ρ : Multiset T.CuspidalDatum.{max u l,u}) = M.cuspidalContent
  ordered : T.IsPrecedenceOrdered (fun i => T.singletonSegment (ρ i))

namespace ColumnOrder
variable {M : T.Multisegment.{max u l,u}} (C : ColumnOrder M n)

/-- An ordinary Langlands head realizes at least one such ordering. -/
theorem of_head {V : letI := T.topology
    SmoothRep.{0,u,max u l} ℂ (GeneralLinear n K.Carrier)}
    (h : (columnLabel M).IsLanglandsHead V) : Nonempty (ColumnOrder M n) := by
  obtain ⟨d,hd,ho,_⟩ := h
  let ρ := fun i => (d.segments i).base
  have he (i) : T.singletonSegment (ρ i) = d.segments i := by
    have hmem : d.segments i ∈ d.multisegment := Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩)
    rw [hd] at hmem
    obtain ⟨a,_,ha⟩ := Multiset.mem_map.mp hmem
    unfold ρ
    rw [← ha]
    rfl
  refine ⟨⟨d.length,ρ,?_,?_,?_⟩⟩
  · refine Eq.trans (Finset.sum_congr rfl ?_) d.degree_sum
    intro i _
    exact (T.singletonSegment_degree (ρ i)).symm.trans (congrArg Segment.degree (he i))
  · have hbase := congrArg (Multiset.map Segment.base) hd
    change Multiset.map Segment.base (List.ofFn d.segments : Multiset T.Segment.{max u l,u}) =
      (M.cuspidalContent.map T.singletonSegment).map Segment.base at hbase
    rw [Multiset.map_coe,List.map_ofFn,Multiset.map_map] at hbase
    exact hbase.trans (Multiset.map_id _)
  · rw [funext he]
    exact ho

abbrev datum := SegmentProductDatum.ofCuspidals T C.ρ C.sum (fun i => (C.ρ i).representative)

theorem label : C.datum.multisegment = columnLabel M := by
  change _ = M.cuspidalContent.map T.singletonSegment
  rw [← C.content,Multiset.map_coe,List.map_ofFn]
  rfl

theorem heads : C.datum.HasSegmentHeads :=
  fun i => MoeglinWaldspurger.Derivation.singleton_isSegmentHead (C.ρ i) _
    (C.ρ i).isRepresentedBy_representative

theorem model : OrderedModel (columnLabel M) C.datum.induced :=
  ⟨C.datum,C.label,C.ordered,C.heads,⟨Iso.refl _⟩⟩

end ColumnOrder
end Order

private theorem generic_of_tempered {n : ℕ} (hn : 0 < n) (ψ : AdditiveCharacter F E)
    (X : MixedSign.Space.{u,max u l} F E n) : letI := (fieldData F E).topology
    X.IsIrreducible → (fieldData F E).IsTempered X.representation →
    ∃ ℓ : functionals (upperUnipotent n E.field) (entrywiseCharacter ψ.complex n)
      X.representation, ℓ ≠ 0 := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let := (fieldData F E).topology
  intro hi ht
  rw [entrywiseCharacter_eq_standardCharacter ψ b]
  obtain ⟨Ω,hΩ⟩ := (analyticTemperedWhittakerType (E.asPadicField (p := p)) ψ
    X.representation hi ht).exists_ne_zero
  exact ⟨Ω,fun h => hΩ (congrArg Subtype.val h)⟩

namespace ColumnOrder
variable {r : RowContext.{u,t,l} F E} {k : ℕ} {d : Fin k → ℕ}
    {Y : ∀ i, ARep nonarchimedean (weilSubgroup F E) (d i)}
    {M : (fieldData F E).Multisegment.{max u l,u}}
    (C : ColumnOrder M (∑ i, d i)) (src : r.Row Y) (tgt : r.Row (fun i => swapRep (Y i)))
    (hy : (columnLabel M).IsLanglandsHead tgt.rep)

include C hy in
theorem finite : letI := (fieldData F E).topology; tgt.normalized.model.HasFiniteLength := by
  let := (fieldData F E).topology
  obtain ⟨e⟩ := tgt.normalized.orderedEquiv tgt.pos hy C.model
  exact Derivative.hasFiniteLength_of_equiv e.symm (C.heads.hasFiniteLength tgt.pos)

/-- Use the actual inducing representation and operator in the target normalization. -/
abbrev complex := sourceComplex r.σ r.square r.continuous tgt.normalized.model
  (C.finite tgt hy) tgt.normalized.op.op tgt.normalized.op.intertwine

/-- Identify this module with the given precedence order of the cuspidal factors. -/
def columns : (C.complex tgt hy).Columns where
  k := C.k
  ρ := C.ρ
  sum := C.sum
  A := fun i => (C.ρ i).representative
  represents := fun i => (C.ρ i).isRepresentedBy_representative
  ordered := C.ordered
  equiv := letI := (fieldData F E).topology
    (tgt.normalized.orderedEquiv tgt.pos hy C.model).some.trans
      (SmoothRep.equivOfIso (SegmentProductDatum.ofCuspidalsInducedIso _ C.ρ C.sum _))

theorem normalized (hc : ∀ Δ ∈ M, HasCenter Δ 0) (hx : M.IsLanglandsHead src.rep) :
    (C.columns tgt hy).NormalizedSource (src.complex r.continuous) r.ψ := by
  let := (fieldData F E).topology
  refine ⟨src.irreducible,?_,rfl,?_,tgt.normalized.functional,
    tgt.normalized.op.nonzero,tgt.normalized.op.normalized⟩
  · change (fieldData F E).supercuspidalSupport src.rep = C.datum.multisegment.cuspidalContent
    rw [C.label,columnLabel_content]
    exact Aubert.SupportGrading.supercuspidalSupport_eq src.irreducible
      (isSupercuspidalSupport_of_isLanglandsHead hx)
  · have ht := (OrderedModel.centered hx hc).tempered src.pos hc
    obtain ⟨Ω,hΩ⟩ := generic_of_tempered src.pos r.ψ src.rep src.irreducible ht
    exact ⟨Ω,hΩ,src.normalized.fixes src.pos Ω⟩

/-- With this order only the Weyl calculation and the sign exponent remain. -/
theorem terminal (hc : ∀ Δ ∈ M, HasCenter Δ 0) (hx : M.IsLanglandsHead src.rep)
    {m : ℕ} (geo : (C.columns tgt hy).WeylData m)
    (hs : MixedCross.sign r.lift Y = (-1 : ℂ)^m) :
    TerminalSign (src.complex r.continuous) tgt.rep tgt.action (MixedCross.sign r.lift Y) :=
  r.terminal_of_columns src tgt (C.normalized src tgt hy hc hx)
    tgt.normalized.proj tgt.normalized.standard.2.1 (fun x => (tgt.normalized.induces x).symm) geo hs

end ColumnOrder
end Langlands.Endoscopy.CoTempered.MixedOperators
