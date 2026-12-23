import Langlands.Endoscopy.CoTempered.MixedTerminalClass
import Langlands.Endoscopy.CoTempered.MixedRight
import Langlands.Representation.Aubert.AdjustedHomogeneousMultiplicativityProof
import Langlands.Representation.Aubert.GradedInductionCommutativityProof
import Langlands.Representation.Aubert.General.SharpIrreducibleReduction

/-! # Comparing actual mixed terminal products by subquotients -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.GLComplex
open GeneralLinear SmoothRep Aubert Aubert.ActualCutComplex
open SmoothRep.FiniteLengthGrothendieckGroup
universe u v
set_option maxHeartbeats 2200000

section Length
variable {G : Type u} [Group G] [TopologicalSpace G] {X Y : SmoothRep.{0,u,v} ℂ G}

private theorem trivial_of_zeroClass (hX : X.HasFiniteLength) (h : ofRepresentation X hX = 0) :
    Subsingleton X := by
  obtain ⟨m,hm,hc⟩ := exists_compositionLength_ofRepresentation X hX
  rw [h,map_zero] at hc
  have h0 : m = 0 := by exact_mod_cast hc.symm
  exact repLength_eq_zero_iff.mp (hm.trans (by rw [h0,Nat.cast_zero]))

/-- Equal classes give an actual equivalence when one module is known to
occur as a subquotient of the other. No semisimplicity is required. -/
theorem equiv_of_subquotient_of_classEq (hX : X.HasFiniteLength) (hY : Y.HasFiniteLength)
    (e : ofRepresentation X hX = ofRepresentation Y hY) (s : IsSubquotient X Y) :
    Nonempty (X.representation.Equiv Y.representation) := by
  obtain ⟨m,hm,hc⟩ := exists_compositionLength_ofRepresentation X hX
  obtain ⟨n,hn,hd⟩ := exists_compositionLength_ofRepresentation Y hY
  rw [e,hd] at hc
  have hnm : n = m := by exact_mod_cast hc
  subst n
  obtain ⟨C,i,q,hi,hq⟩ := isSubquotient_iff_exists.mp s
  have hi' := Derivative.LevelCalculus.isShortExact_mkQ i hi
  have hq' := Derivative.LevelCalculus.isShortExact_kernelι q hq
  let Q := quotient Y (hom i).range
  let K := (hom q).ker.toRepresentation
  have hb : repLength Y.representation = repLength C.representation + repLength Q.representation :=
    repLength_eq_add_of_exact (hom i) (hom (mkQ Y (hom i).range)) hi hi'.surjective hi'.exact
  have ha : repLength C.representation = repLength K + repLength X.representation :=
    repLength_eq_add_of_exact (hom (kernelι q)) (hom q) hq'.injective hq hq'.exact
  rw [hn,ha,hm,add_comm (repLength K),add_assoc] at hb
  have hz : repLength K + repLength Q.representation = 0 :=
    ENat.add_right_injective_of_ne_top (ENat.natCast_ne_top m)
      (hb.symm.trans (add_zero _).symm)
  obtain ⟨hk,hr⟩ := add_eq_zero.mp hz
  have h1 : Function.Injective (hom q) := by
    have hs : Subsingleton (hom q).ker.toSubmodule := repLength_eq_zero_iff.mp hk
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact congrArg Subtype.val (hs.elim (⟨x,hx⟩ : (hom q).ker.toSubmodule) 0)
  have h2 : Function.Surjective (hom i) := by
    have hs : Subsingleton Q := repLength_eq_zero_iff.mp hr
    intro y
    change y ∈ (hom i).toLinearMap.range
    rw [hi'.exact]
    exact hs.elim _ _
  exact ⟨((hom q).ofBijective ⟨h1,hq⟩).symm.trans ((hom i).ofBijective ⟨hi,h2⟩)⟩
end Length

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {D : E.TopologicalData}
    {a b i j : ℕ}
    {A : letI := D.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear a E.Carrier)}
    {B : letI := D.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear b E.Carrier)}

private theorem trivial_product (hA : letI := D.topology; A.HasFiniteLength)
    (hB : letI := D.topology; B.HasFiniteLength) (h : Subsingleton A ∨ Subsingleton B) :
    letI := D.topology; Subsingleton ((D.binaryNormalizedProductFunctor a b).obj (A,B)) := by
  let := D.topology
  apply trivial_of_zeroClass (binaryProduct_preservesFiniteLength.{u,v} E D a b A B hA hB)
  let hx := binaryProductExactness.{u,v} E D
  refine (binaryProductK0_classes E D hx a b ⟨A,hA⟩ ⟨B,hB⟩).symm.trans ?_
  rcases h with h | h
  · have hz : ofObject ⟨A,hA⟩ = 0 :=
      IrreducibleGrothendieckProof.ofRepresentation_eq_zero_of_subsingleton A hA
    rw [hz,map_zero]
    rfl
  · have hz : ofObject ⟨B,hB⟩ = 0 :=
      IrreducibleGrothendieckProof.ofRepresentation_eq_zero_of_subsingleton B hB
    rw [hz,map_zero]

/-- The terminal degree of the product has the extra cut between the
factors. The class calculation includes reducible Levi presentations. -/
theorem SupportAt.productClass (s : SupportAt.{u,v} D A i) (t : SupportAt.{u,v} D B j)
    (ha : 0 < a) (hb : 0 < b) (hA : letI := D.topology; A.HasFiniteLength)
    (hB : letI := D.topology; B.HasFiniteLength) : letI := D.topology
    TerminalClass.{u,v} D ((D.binaryNormalizedProductFunctor a b).obj (A,B))
      (binaryProduct_preservesFiniteLength.{u,v} E D a b A B hA hB) (i+j+1) := by
  let := D.topology
  let Φ := D.binaryNormalizedProductFunctor.{u,max u v} a b
  have hf := binaryProduct_preservesFiniteLength.{u,v} E D a b
  refine s.inductionOn hA (fun U hU => TerminalClass.{u,v} D (Φ.obj (U,B)) (hf U B hU hB)
    (i+j+1)) (fun U hU h0 => TerminalClass.zero _ (trivial_product hU hB (.inl h0))) ?_
      (fun e => TerminalClass.middle (e.rightProduct b B hB))
  intro U hU hu su
  refine t.inductionOn hB (fun V hV => TerminalClass.{u,v} D (Φ.obj (U,V)) (hf U V hU hV)
    (i+j+1)) (fun V hV h0 => TerminalClass.zero _ (trivial_product hU hV (.inr h0))) ?_
      (fun e => TerminalClass.middle (e.leftProduct a U hU))
  intro V hV hv sv
  have c := (su.cuspidal ha hu).product (sv.cuspidal hb hv) ha hb
  exact (c.support (by omega)).terminalClass (by omega) (hf U V hU hV)

/-- The reversed normalized product of terminal quotients in the original
rank, equipped with its finite-length proof. -/
def oppositeTerminals (D : E.TopologicalData) {a b : ℕ}
    {A : letI := D.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear a E.Carrier)}
    {B : letI := D.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear b E.Carrier)}
    (hA : letI := D.topology; A.HasFiniteLength) (hB : letI := D.topology; B.HasFiniteLength)
    (i j : ℕ) : letI := D.topology
    FiniteLengthObject.{0,u,max u v} ℂ (GeneralLinear (a+b) E.Carrier) :=
  letI := D.topology
  let U := terminalObject.{u,v} E D A hA i
  let V := terminalObject.{u,v} E D B hB j
  let W := (D.binaryNormalizedProductFunctor b a).obj (V.val,U.val)
  ⟨(Derivative.generalLinearRankCast D (Nat.add_comm b a)).obj W,
    Derivative.ProductDerivativesFiniteLength.hasFiniteLength_rankCast D _ W
      (binaryProduct_preservesFiniteLength.{u,v} E D b a V.val U.val V.property U.property)⟩

namespace SupportAt

variable (s : SupportAt.{u,v} D A i) (t : SupportAt.{u,v} D B j) (ha : 0 < a) (hb : 0 < b)
    (hA : letI := D.topology; A.HasFiniteLength) (hB : letI := D.topology; B.HasFiniteLength)
include s t ha hb

/-- Exact equality of the two classes at the terminal product degree. -/
theorem oppositeClass : letI := D.topology
    let P := (D.binaryNormalizedProductFunctor a b).obj (A,B)
    let hP := binaryProduct_preservesFiniteLength.{u,v} E D a b A B hA hB
    ofObject (terminalObject.{u,v} E D P hP (i+j+1)) =
      ofObject (oppositeTerminals.{u,v} D hA hB i j) := by
  let := D.topology
  let hx := binaryProductExactness.{u,v} E D
  let U := terminalObject.{u,v} E D A hA i
  let V := terminalObject.{u,v} E D B hB j
  let W := (D.binaryNormalizedProductFunctor b a).obj (V.val,U.val)
  have hW := binaryProduct_preservesFiniteLength.{u,v} E D b a V.val U.val V.property U.property
  have he : ofObject (terminalObject.{u,v} E D ((D.binaryNormalizedProductFunctor a b).obj (A,B))
      (binaryProduct_preservesFiniteLength.{u,v} E D a b A B hA hB) (i+j+1)) =
      binaryProductK0 E D hx a b (ofObject U) (ofObject V) := by
    refine (s.productClass t ha hb hA hB).eq.symm.trans ?_
    refine (congrArg (adjustedOperator.{u,v} E D (a+b))
      (binaryProductK0_classes E D hx a b ⟨A,hA⟩ ⟨B,hB⟩).symm).trans ?_
    refine (adjustedHomogeneousMultiplicativity.{u,v} E D hx a b _ _).trans ?_
    exact congrArg₂ (fun x y => binaryProductK0 E D hx a b x y)
      (s.terminalClass ha hA).eq (t.terminalClass hb hB).eq
  apply (show Function.Injective (gradedInclusion.{u,v} E D (a+b)) from DirectSum.of_injective _)
  refine (congrArg (gradedInclusion E D (a+b)) he).trans ?_
  refine (gradedMultiplication_homogeneous E D hx a b _ _).symm.trans ?_
  refine (gradedMultiplication_comm E D hx _ _).trans ?_
  refine (gradedMultiplication_homogeneous E D hx b a _ _).trans ?_
  exact (congrArg (gradedInclusion E D (b+a)) (binaryProductK0_classes E D hx b a V U)).trans
    (gradedInclusion_rankCast.{u,v} E D (Nat.add_comm b a) W hW).symm

/-- A subquotient in either direction suffices for the ordinary terminal
product comparison, in particular a surjective map from the opposite product. -/
theorem oppositeEquiv : letI := D.topology
    let P := (D.binaryNormalizedProductFunctor a b).obj (A,B)
    let hP := binaryProduct_preservesFiniteLength.{u,v} E D a b A B hA hB
    let X := (terminalObject.{u,v} E D P hP (i+j+1)).val
    let Y := (oppositeTerminals.{u,v} D hA hB i j).val
    IsSubquotient X Y ∨ IsSubquotient Y X → Nonempty (X.representation.Equiv Y.representation) := by
  let := D.topology
  intro P hP X Y h
  have e := s.oppositeClass t ha hb hA hB
  have hX := (terminalObject.{u,v} E D P hP (i+j+1)).property
  have hY := (oppositeTerminals.{u,v} D hA hB i j).property
  rcases h with h | h
  · exact equiv_of_subquotient_of_classEq hX hY e h
  · exact (equiv_of_subquotient_of_classEq hY hX e.symm h).map (fun f => f.symm)

/-- If either side is irreducible, the class calculation gives the ordinary
terminal comparison without any further map. -/
theorem oppositeEquivOfSimple : letI := D.topology
    let P := (D.binaryNormalizedProductFunctor a b).obj (A,B)
    let hP := binaryProduct_preservesFiniteLength.{u,v} E D a b A B hA hB
    let X := (terminalObject.{u,v} E D P hP (i+j+1)).val
    let Y := (oppositeTerminals.{u,v} D hA hB i j).val
    X.IsIrreducible ∨ Y.IsIrreducible → Nonempty (X.representation.Equiv Y.representation) := by
  let := D.topology
  intro P hP X Y h
  have e := s.oppositeClass t ha hb hA hB
  have hX := (terminalObject.{u,v} E D P hP (i+j+1)).property
  have hY := (oppositeTerminals.{u,v} D hA hB i j).property
  rcases h with h | h
  · exact ((ofRepresentation_eq_irreducible_iff Y X hY h hX).mp e.symm).map (fun f => f.symm)
  · exact (ofRepresentation_eq_irreducible_iff X Y hX h hY).mp e

end SupportAt
end Langlands.Endoscopy.TwistedAubert.GLComplex
