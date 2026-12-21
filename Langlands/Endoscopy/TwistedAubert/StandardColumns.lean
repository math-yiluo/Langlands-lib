import Langlands.Endoscopy.TwistedAubert.StandardMultiplicity
import Langlands.Endoscopy.CoTempered.MixedExistence
import Langlands.Representation.Aubert.LanglandsHeadDuality
import Langlands.Representation.Classification.MoeglinWaldspurgerListCut
import Langlands.Representation.Classification.SpehNeighborRectangleLengthBound
import Langlands.Representation.CuspidalSupport.CuspidalTensorProof

/-! # The terminal representation and the head of an ordered cuspidal product -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.GLComplex
open Aubert Aubert.ActualCutComplex GeneralLinear SmoothRep CuspidalSupport
open Aubert.SegmentPolynomialSurjectivity Aubert.LanglandsHeadDuality
open PadicField.TopologicalData
open SmoothRep.IrreducibleGrothendieckProof
universe u v
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {D : E.TopologicalData} {n : ℕ}
  {X Y Z : GLComplex.{u,v} D n} {B : BlockShape n}

/-- An ordered list of supercuspidal factors realizing the input of the
middle complex. The segments used for the ordering each have length one. -/
structure Columns (Y : GLComplex.{u,v} D n) where
  k : ℕ
  ρ : Fin k → D.CuspidalDatum.{max u v,u}
  sum : ∑ i, (ρ i).rank = n
  A : letI := D.topology
      ∀ i, SupercuspidalRep.{u,max u v} (F := E.Carrier) (n := (ρ i).rank)
  represents : ∀ i, (ρ i).IsRepresentedBy (A i)
  ordered : (SegmentProductDatum.ofCuspidals D ρ sum A).IsPrecedenceOrdered
  equiv : letI := D.topology
    Y.A.representation.Equiv (D.cuspidalProductInduced ρ sum A).representation

namespace Columns
variable (L : Columns Y)

abbrev shape := D.cuspidalShape L.ρ L.sum
abbrev datum := SegmentProductDatum.ofCuspidals D L.ρ L.sum L.A

theorem induced (hn : 0 < n) : Y.Induced L.shape := by
  let := D.topology
  obtain ⟨hirr,_,hc⟩ := glCuspidalTensor.{max u v,u} p E D n hn L.shape L.A
  exact ⟨_,hasFiniteLength_of_isIrreducible hirr,hc,⟨L.equiv⟩⟩

def comparison : letI := D.topology
    Y.A.representation.Equiv L.datum.induced.representation :=
  letI := D.topology
  L.equiv.trans (equivOfIso (SegmentProductDatum.ofCuspidalsInducedIso D L.ρ L.sum L.A).symm)

theorem heads : L.datum.HasSegmentHeads :=
  fun i => MoeglinWaldspurger.Derivation.singleton_isSegmentHead (L.ρ i) (L.A i) (L.represents i)

theorem label (s : Sequence X Y Z) : letI := D.topology
    ∀ hX : X.A.IsIrreducible, IsLabel E D L.datum.multisegment n
      (GeneralLinear.irreducibleIsoClass n E.Carrier X.A hX) := by
  let := D.topology
  intro hX
  exact ⟨X.A,hX,rfl,L.datum,rfl,L.ordered,
    SegmentProductDatum.ofCuspidals_hasSegmentSocles D L.ρ L.sum L.A L.represents,
    hX,L.comparison.toIntertwiningMap.comp s.i,L.comparison.injective.comp s.inj⟩

variable (ψ : @HarmonicAnalysis.UnitaryAdditiveCharacter E.Carrier _ D.topology)
    {P : letI := D.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear n E.Carrier)}
    (q : letI := D.topology; Y.A.representation.IntertwiningMap P.representation)

set_option maxHeartbeats 1200000 in
include L in
theorem head (hP : letI := D.topology; P.IsIrreducible) (hq : Function.Surjective q) :
    L.datum.multisegment.IsLanglandsHead P := by
  let := D.topology
  have hh : Langlands.Classification.IsIrreducibleQuotient
      Y.A.representation P.representation := ⟨hP,q,hq⟩
  have ht := Langlands.Classification.IsIrreducibleQuotient.of_equiv
    (ρ := Y.A.representation) (ρ' := L.datum.induced.representation)
    (π := P.representation) L.comparison hh
  exact Langlands.Classification.SpehNeighborProduct.isLanglandsHead_of_isLanglandsQuotient.{u,v}
    E D L.datum P ⟨L.ordered,L.heads,ht⟩

include L ψ in
theorem dual (s : Sequence X Y Z) (hX : letI := D.topology; X.A.IsIrreducible)
    (hP : letI := D.topology; P.IsIrreducible) (hq : Function.Surjective q) :
    letI := D.topology
    gradedAdjustedOperator E D (basisClass E D n
      (GeneralLinear.irreducibleIsoClass n E.Carrier X.A hX)) =
    basisClass E D n (GeneralLinear.irreducibleIsoClass n E.Carrier P hP) := by
  let := D.topology
  let hx := binaryProductExactness.{u,v} E D
  exact gradedAdjustedOperator_label E D hx (gradedInductionRingLaws E D hx) ψ
    L.datum.multisegment n _ (L.label s hX) P hP (L.head q hP hq)

include L ψ in
/-- The head occurs with multiplicity one, computed by transporting the
coefficient of the Zelevinsky label through the graded Aubert operator. -/
theorem once (s : Sequence X Y Z) (hX : letI := D.topology; X.A.IsIrreducible)
    (hP : letI := D.topology; P.IsIrreducible) (hq : Function.Surjective q) :
    letI := D.topology
    compositionMultiplicity ⟨Y.A,Y.finite⟩ P = 1 := by
  let := D.topology
  let hx := binaryProductExactness.{u,v} E D
  let hl := gradedInductionRingLaws E D hx
  have hfin := hasFiniteLength_induced_of_irreducible E D L.datum
    (fun i => isIrreducible_of_isSegmentHead E D (L.heads i))
  have hclass : GeneralLinear.finiteLengthClass n E.Carrier Y.A Y.finite =
      GeneralLinear.finiteLengthClass n E.Carrier L.datum.induced hfin :=
    FiniteLengthGrothendieckGroup.ofRepresentation_eq_of_equiv Y.finite hfin L.comparison
  have h := L.dual ψ q s hX hP hq
  have hinv := congrArg (gradedAdjustedOperator E D) h
  rw [adjustedInvolutivity] at hinv
  have he := coeff_gradedAdjustedOperator E D hinv.symm
    (gradedInclusion E D n (GeneralLinear.finiteLengthClass n E.Carrier Y.A Y.finite))
  rw [coeff_gradedInclusion_ofRepresentation, hclass,
    gradedAdjustedOperator_headInduced E D hx hl L.datum L.heads hfin,
    coeff_zeta_eq_one_of_isLabel E D hx hl ψ (L.label s hX)] at he
  exact_mod_cast he.symm

include L ψ in
theorem ordinaryImage (s : Sequence X Y Z) (hX : letI := D.topology; X.A.IsIrreducible)
    (hP : letI := D.topology; P.IsIrreducible) (hq : Function.Surjective q) :
    X.OrdinaryImage P hP := by
  let := D.topology
  have h := L.dual ψ q s hX hP hq
  rw [basisClass_irreducibleIsoClass, basisClass_irreducibleIsoClass,
    gradedAdjustedOperator_homogeneous] at h
  have hu := congrArg (fun z => z n) h
  rw [gradedInclusion_apply_self, gradedInclusion_apply_self,
    adjustedOperator_irreducible E D n X.A hX] at hu
  rcases supportSign_eq_one_or_neg_one.{u,v} E D n (SmoothRep.irreducibleIsoClass X.A hX) with
    hs | hs
  · rw [hs, one_smul] at hu
    exact Or.inl hu
  · rw [hs, neg_smul, one_smul] at hu
    exact Or.inr ((neg_neg _).symm.trans (congrArg Neg.neg hu))

open MeasureTheory

set_option maxHeartbeats 1400000 in
include L ψ in
/-- Compare the action on the terminal object with the one induced on the
irreducible quotient, for any prescribed support of the input. -/
theorem detects {r : ℕ} {C : BlockShape n} (hn : 0 < n) (s : Sequence X Y Z)
    (sizes : PairSizes n r) (geo : Y.Geometric sizes) (hs : X.Supported C)
    (hX : letI := D.topology; X.A.IsIrreducible)
    (hP : letI := D.topology; P.IsIrreducible) (hq : Function.Surjective q) :
    letI := D.topology
    ∀ [IsTopologicalGroup (GeneralLinear n E.Carrier)] [T2Space (GeneralLinear n E.Carrier)]
      [LocallyCompactSpace (GeneralLinear n E.Carrier)]
      [TotallyDisconnectedSpace (GeneralLinear n E.Carrier)]
      [MeasurableSpace (GeneralLinear n E.Carrier)] [BorelSpace (GeneralLinear n E.Carrier)]
      (μ : Measure (GeneralLinear n E.Carrier)) [μ.IsHaarMeasure],
    Function.Involutive X.θ → ∀ A : P ≃ₗ[ℂ] P, (∀ y, q (Y.T y) = A (q y)) →
    ∃ t : (X.last (C.length - 1)).val.representation.IntertwiningMap P.representation,
      X.traceDiagram.Detects (C.length - 1) (t.comp (X.projection _)) A.toLinearMap
        ((-1 : ℂ)^r) := by
  let := D.topology
  intro _ _ _ _ _ _ μ _ hθ A hA
  let H : SimpleHead ⟨Y.A,Y.finite⟩ P := ⟨q,hq,hP,L.once ψ q s hX hP hq⟩
  obtain ⟨e⟩ := X.last_equiv C hs P hP (L.ordinaryImage ψ q s hX hP hq)
  let t := e.toIntertwiningMap
  refine ⟨t,s.detects (L.induced hn) sizes geo hs μ hθ hX H A hA t ?_⟩
  let : P.representation.IsIrreducible := hP
  let : Nontrivial P := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear n E.Carrier))
    P.representation.asModule
  obtain ⟨w,hw⟩ := exists_ne (0 : P)
  obtain ⟨x,rfl⟩ := e.surjective w
  intro h
  exact hw (congrArg (fun f => (f : (X.last (C.length - 1)).val.representation.IntertwiningMap
    P.representation) x) h)

include L ψ in
theorem terminalComparison {r : ℕ} (hn : 0 < n) (s : Sequence X Y Z)
    (sizes : PairSizes n r) (geo : Y.Geometric sizes)
    (hX : letI := D.topology; X.A.IsIrreducible)
    (hP : letI := D.topology; P.IsIrreducible) (hq : Function.Surjective q) :
    letI := D.topology
    ∀ [IsTopologicalGroup (GeneralLinear n E.Carrier)] [T2Space (GeneralLinear n E.Carrier)]
      [LocallyCompactSpace (GeneralLinear n E.Carrier)]
      [TotallyDisconnectedSpace (GeneralLinear n E.Carrier)]
      [MeasurableSpace (GeneralLinear n E.Carrier)] [BorelSpace (GeneralLinear n E.Carrier)]
      (μ : Measure (GeneralLinear n E.Carrier)) [μ.IsHaarMeasure],
    Function.Involutive X.θ → ∀ A : P ≃ₗ[ℂ] P, (∀ y, q (Y.T y) = A (q y)) →
    X.TerminalComparison P.representation A ((-1 : ℂ)^r) := by
  let := D.topology
  intro _ _ _ _ _ _ μ _ hθ A hA
  have hs := (s.supported (L.induced hn).supported).1
  obtain ⟨t,ht⟩ := L.detects ψ q hn s sizes geo hs hX hP hq μ hθ A hA
  exact ⟨_,t,hs,ht⟩

end Columns
end Langlands.Endoscopy.TwistedAubert.GLComplex
