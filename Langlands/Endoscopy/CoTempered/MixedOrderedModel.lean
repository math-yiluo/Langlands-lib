import Langlands.Endoscopy.CoTempered.MixedRowSequence
import Langlands.Endoscopy.CoTempered.MixedRight
import Langlands.Representation.Classification.LanglandsDatumRealization
import Langlands.Representation.Classification.SquareIntegrableEqualExponentGroupingProof
import Langlands.Representation.NormalizedIntertwining.SpehBlockImage
import Langlands.Representation.Classification.OrderedSegmentSquareIntegrableConversionProof
import Langlands.Representation.Classification.RegularLanglandsDataUniquenessProof
import Langlands.Representation.RankinSelberg.LanglandsLFactor

/-! # Ordinary identification of both terms by their Langlands labels -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedOperators
open _root_.CategoryTheory GeneralLinear Langlands.Classification
open Langlands.Classification.SpehPair Langlands.Classification.SegmentCenter
open PadicField.TopologicalData TwistedAubert.GLComplex
open Langlands.LocalFactor CommonClosure
universe u t l
set_option maxHeartbeats 1800000

variable {p : ℕ} [Fact p.Prime] {K : PadicField.{u} p} {H : K.TopologicalData}
    {n a : ℕ} {M N : H.Multisegment.{max u l,u}}
    {X Y : letI := H.topology; SmoothRep.{0,u,max u l} ℂ (GeneralLinear n K.Carrier)}
    {P : letI := H.topology; SmoothRep.{0,u,max u l} ℂ (GeneralLinear a K.Carrier)}

/-- A realization of the whole ordered induction of segment heads. -/
def OrderedModel (M : H.Multisegment.{max u l,u})
    (X : letI := H.topology; SmoothRep.{0,u,max u l} ℂ (GeneralLinear n K.Carrier)) : Prop :=
  letI := H.topology
  ∃ d : H.SegmentProductDatum.{max u l,u} n,
    d.multisegment = M ∧ d.IsPrecedenceOrdered ∧ d.HasSegmentHeads ∧ Nonempty (d.induced ≅ X)

namespace OrderedModel

theorem rankCast (x : OrderedModel M X) {b : ℕ} (h : n = b) : letI := H.topology
    OrderedModel M ((Derivative.generalLinearRankCast H h).obj X) := by
  subst b
  exact x

theorem centered (h : M.IsLanglandsHead X) (hc : ∀ C ∈ M, HasCenter C 0) :
    OrderedModel M X := by
  let := H.topology
  obtain ⟨d,rfl,ho,hh,h⟩ := h
  have hi := (Original.centered d hh hc).1
  obtain ⟨e⟩ := h.nonempty_equiv_of_quotient hi (Representation.IntertwiningMap.id _) (fun x => ⟨x,rfl⟩)
  exact ⟨d,rfl,ho,hh,⟨SmoothRep.mkIso e⟩⟩

theorem product (x : OrderedModel M X) (y : OrderedModel N P) (hn : 0 < n) (ha : 0 < a)
    (h : ∀ B ∈ M, ∀ C ∈ N, ¬ B.Precedes C) : letI := H.topology
    OrderedModel (M + N) ((H.binaryNormalizedProductFunctor n a).obj (X,P)) := by
  let := H.topology
  obtain ⟨d,rfl,ho,hh,⟨e⟩⟩ := x
  obtain ⟨d',rfl,ho',hh',⟨e'⟩⟩ := y
  have eq : twoBlockFactors hn ha X P = Parabolic.pairSmoothFamily H X P := by
    funext i
    fin_cases i <;> rfl
  rw [BinaryProductBridge.binaryNormalizedProductFunctor_obj_eq_twoBlocks K H hn ha,eq]
  refine ⟨pairDatum hn ha d d',pairDatum_multisegment hn ha d d',?_,
    pairDatum_hasSegmentHeads hn ha hh hh',⟨pairDatumInducedIso hn ha d d' ≪≫ prodIso hn ha e e'⟩⟩
  apply pairDatum_isPrecedenceOrdered hn ha ho ho'
  exact fun i j => h _ (Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩)) _
    (Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨j,rfl⟩))

/-- Transfer the Langlands head of the label to a given realization of its product. -/
theorem head (x : OrderedModel M X) (h : M.IsLanglandsHead Y) : letI := H.topology
    IsIrreducibleHead X.representation Y.representation := by
  let := H.topology
  obtain ⟨d,rfl,ho,hh,⟨e⟩⟩ := x
  obtain ⟨d',hd,ho',hh',h⟩ := h
  obtain ⟨i⟩ := orderedSegmentHeadProductIndependence.{u,l} K H _ d' d ho' ho hh' hh hd
  exact h.of_equiv (SmoothRep.equivOfIso (i ≪≫ e))

theorem irreducibleEquiv (x : OrderedModel M X) (h : M.IsLanglandsHead Y)
    (hi : letI := H.topology; X.IsIrreducible) : letI := H.topology
    Nonempty (Y.representation.Equiv X.representation) := by
  let := H.topology
  obtain ⟨e⟩ := (x.head h).nonempty_equiv_of_quotient hi (Representation.IntertwiningMap.id _)
    (fun v => ⟨v,rfl⟩)
  exact ⟨e.symm⟩

/-- Group equal exponents in a square-integrable realization of the ordered product. -/
theorem presentation (x : OrderedModel M X) (hn : 0 < n) : letI := H.topology
    ∃ d : H.TemperedLanglandsDatum.{max u l,u} n, Nonempty (X ≅ d.standardModule) := by
  let := H.topology
  obtain ⟨d,_,ho,hh,⟨e⟩⟩ := x
  obtain ⟨a,⟨i⟩,_⟩ := orderedSegmentSquareIntegrableConversion.{u,l} K H n hn d ho hh
  obtain ⟨_,b,_,_,_,_,_,⟨j⟩⟩ := squareIntegrableEqualExponentGrouping.{u,l} K H n hn a
  exact ⟨b,⟨e.symm ≪≫ i ≪≫ j⟩⟩

end OrderedModel

variable {F : PadicField.{u} p} {E : Extension F} {σ : E.field ≃ₐ[F.Carrier] E.field}
    {hσ : σ * σ = 1} {ψ : AdditiveCharacter F E}
    {A B : MixedSign.Space.{u,max u l} F E n} {act : A ≃ₗ[ℂ] A}

/-- The module in Arthur's normalization is determined by its quotient's
Langlands label, even if the prescribed model is in segment order. -/
theorem ArthurNormalized.orderedEquiv (r : ArthurNormalized.{u,l} σ hσ ψ A act) (hn : 0 < n)
    {L : (fieldData F E).Multisegment.{max u l,u}}
    (hA : L.IsLanglandsHead A) (hB : OrderedModel L B) : letI := (fieldData F E).topology
    Nonempty (r.model.representation.Equiv B.representation) := by
  let := (fieldData F E).topology
  let d₀ : (fieldData F E).TemperedLanglandsDatum.{l,u} n :=
    ⟨r.shape,r.blocks,r.irreducible,r.tempered,r.exponents,r.decreasing⟩
  let d := d₀.universeLift.{u,l,u}
  have h₀ : d₀.standardModule = r.model :=
    NormalizedIntertwining.twistedProductInduced_eq_induced_real (fieldData F E)
      r.shape r.blocks r.exponents
  let i : r.model ≅ d.standardModule :=
    eqToIso h₀.symm ≪≫ SmoothRep.mkIso (d₀.universeLiftStandardModuleEquiv.{u,l,u})
  obtain ⟨e,⟨j⟩⟩ := hB.presentation hn
  have hd : d.IsLanglandsQuotient A := IsIrreducibleQuotient.of_equiv (SmoothRep.equivOfIso i)
    ⟨r.standard.2.2.1.1,r.proj,r.standard.2.1⟩
  obtain ⟨hI,q,hq,_⟩ := hB.head hA
  have he : e.IsLanglandsQuotient A :=
    IsIrreducibleQuotient.of_equiv (SmoothRep.equivOfIso j) ⟨hI,q,hq⟩
  obtain ⟨a,ha,hb⟩ := glRegularLanglandsDataUniqueness.{u,l} p (E.asPadicField (p := p))
    (fieldData F E) n hn d e A A hd he ⟨Iso.refl A⟩
  obtain ⟨k⟩ := d.nonempty_standardModule_iso_of_matching e a ha hb
  exact ⟨SmoothRep.equivOfIso (i ≪≫ k ≪≫ j.symm)⟩

end Langlands.Endoscopy.CoTempered.MixedOperators
