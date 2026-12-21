import Langlands.Endoscopy.CoTempered.MixedSupport
import Langlands.Representation.Aubert.TerminalProductStatement

/-! # Ordinary terminal models for the mixed GL induction -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.GLComplex
open _root_.CategoryTheory GeneralLinear Classification Classification.SpehPair
open Aubert Aubert.ActualCutComplex CuspidalSupport PadicField.TopologicalData
universe u v
set_option maxHeartbeats 1200000

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {D : E.TopologicalData} {a b n : ℕ}
    {A X : letI := D.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear a E.Carrier)}
    {B Y : letI := D.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear b E.Carrier)}
    {M N : D.Multisegment.{max u v,u}} {i j : ℕ}

/-- A model of the ordinary terminal quotient in a specified degree.
There is no self-duality condition on the source or target. -/
def DualAt (D : E.TopologicalData) {a : ℕ}
    (A X : letI := D.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear a E.Carrier))
    (i : ℕ) : Prop :=
  letI := D.topology
  ∃ hA : A.HasFiniteLength,
    Nonempty ((terminalObject.{u,v} E D A hA i).val.representation.Equiv X.representation)

/-- Ordinary support, also applicable to a single non-self-dual half-shift. -/
def SupportAt (D : E.TopologicalData) {a : ℕ}
    (A : letI := D.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear a E.Carrier))
    (i : ℕ) : Prop :=
  letI := D.topology
  ∃ (S : BlockShape a) (σ : SmoothRep.{0,u,max u v} ℂ (S.Levi E.Carrier)),
    σ.HasFiniteLength ∧ IsLeviQuasicuspidal S σ.representation ∧
      SmoothRep.IsSubquotient A ((D.normalizedParabolicInductionFunctor S).obj σ) ∧
      S.length - 1 = i

theorem SupportAt.standard (ha : 0 < a) (hA : IsStandardQuotient M A) :
    SupportAt.{u,v} D A (supportDegree M) ∧ 0 < M.cuspidalContent.card := by
  let := D.topology
  obtain ⟨d,_,hd,rfl,q,hq⟩ := hA
  let L := segmentHeadProductCuspidalQuotient D d hd
  let S := D.cuspidalShape L.members L.rank_sum
  have hc := glCuspidalTensor p E D a ha S L.representatives
  have he : S.length = d.multisegment.cuspidalContent.card := by
    change L.length = _
    rw [← L.content_eq]
    simp
  exact ⟨⟨S,FiniteTensor.externalSmoothObject (fun i => (L.representatives i).obj),
    SmoothRep.hasFiniteLength_of_isIrreducible hc.1, hc.2.2,
    SmoothRep.IsQuotient.isSubquotient ⟨L.quotientMap ≫ q, hq.comp L.surjective⟩,
    congrArg (· - 1) he⟩, he ▸ length_pos_of_pos S ha⟩

namespace DualAt

theorem rankCast (h : DualAt.{u,v} D A X i) (e : a = n) :
    letI := D.topology
    let F := Derivative.generalLinearRankCast.{u,max u v} D e
    DualAt.{u,v} D (F.obj A) (F.obj X) i := by
  subst n
  exact h

theorem equiv (h : DualAt.{u,v} D A X i)
    {W : letI := D.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear a E.Carrier)}
    (e : letI := D.topology; X.representation.Equiv W.representation) :
    DualAt.{u,v} D A W i := by
  let := D.topology
  obtain ⟨hA,⟨f⟩⟩ := h
  exact ⟨hA,⟨f.trans e⟩⟩

private theorem cast_back {V : letI := D.topology
    SmoothRep.{0,u,max u v} ℂ (GeneralLinear b E.Carrier)}
    (e : a = b) :
    letI := D.topology
    DualAt.{u,v} D A ((Derivative.generalLinearRankCast D e.symm).obj V) i →
    DualAt.{u,v} D ((Derivative.generalLinearRankCast D e).obj A) V i := by
  subst b
  exact id

/-- The ordinary matrix opposite-induction assertion identifies the terminal
model of the product. Cast the input rank so the output is an uncast binary product. -/
theorem product (op : TerminalProductStatement.{u,v}) (ha : 0 < a) (hb : 0 < b)
    (sA : SupportAt.{u,v} D A i) (sB : SupportAt.{u,v} D B j)
    (eA : DualAt.{u,v} D A X i) (eB : DualAt.{u,v} D B Y j) :
    letI := D.topology
    DualAt.{u,v} D ((Derivative.generalLinearRankCast D (Nat.add_comm a b)).obj
      ((D.binaryNormalizedProductFunctor a b).obj (A,B)))
      ((D.binaryNormalizedProductFunctor b a).obj (Y,X)) (i+j+1) := by
  let := D.topology
  obtain ⟨S,σ,hσ,hc,hs,rfl⟩ := sA
  obtain ⟨T,τ,hτ,hd,ht,rfl⟩ := sB
  obtain ⟨hA,⟨f⟩⟩ := eA
  obtain ⟨hB,⟨g⟩⟩ := eB
  obtain ⟨t⟩ := op E D a b ha hb A B hA hB S T σ τ hσ hc hs hτ hd ht
  let F := Derivative.generalLinearRankCast.{u,max u v} D (Nat.add_comm b a)
  let Φ := D.binaryNormalizedProductFunctor.{u,max u v} b a
  apply cast_back (Nat.add_comm a b)
  exact ⟨binaryProduct_preservesFiniteLength.{u,v} E D a b A B hA hB,
    ⟨t.trans (SmoothRep.equivOfIso (F.mapIso
      (Φ.mapIso (Iso.prod (SmoothRep.mkIso g) (SmoothRep.mkIso f)))))⟩⟩

/-- For standard inputs the degree used by `Sequence.signedOn` is the
sum of the two individual degrees plus one. -/
theorem standardProduct (op : TerminalProductStatement.{u,v}) (ha : 0 < a) (hb : 0 < b)
    (sA : IsStandardQuotient M A) (sB : IsStandardQuotient N B)
    (eA : DualAt.{u,v} D A X (supportDegree M)) (eB : DualAt.{u,v} D B Y (supportDegree N)) :
    letI := D.topology
    DualAt.{u,v} D ((Derivative.generalLinearRankCast D (Nat.add_comm a b)).obj
      ((D.binaryNormalizedProductFunctor a b).obj (A,B)))
      ((D.binaryNormalizedProductFunctor b a).obj (Y,X)) (supportDegree (N+M)) := by
  let := D.topology
  obtain ⟨sa,ma⟩ := SupportAt.standard ha sA
  obtain ⟨sb,mb⟩ := SupportAt.standard hb sB
  have h : supportDegree (N+M) = supportDegree M + supportDegree N + 1 := by
    simp only [supportDegree, Multisegment.cuspidalContent_add, Multiset.card_add]
    omega
  rw [h]
  exact product op ha hb sa sb eA eB

end DualAt
end Langlands.Endoscopy.TwistedAubert.GLComplex
