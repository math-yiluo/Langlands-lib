import Langlands.Endoscopy.CoTempered.MixedInvolution
import Langlands.Representation.CuspidalSupport.BinaryProductSupport
import Langlands.Representation.Classification.SegmentHeadDerivativeSupportLengthTwo

/-! # Cuspidal presentations retained under binary induction -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.GLComplex
open _root_.CategoryTheory GeneralLinear Classification Classification.SpehPair
open CuspidalSupport PadicField.TopologicalData
universe u v
set_option maxHeartbeats 1200000

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {D : E.TopologicalData} {a b n i j : ℕ}
    {A X : letI := D.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear a E.Carrier)}
    {B : letI := D.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear b E.Carrier)}

/-- An occurrence in an ordered induction from individual supercuspidals,
retaining enough data to concatenate presentations of reducible modules. -/
def CuspidalAt (D : E.TopologicalData) {a : ℕ}
    (A : letI := D.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear a E.Carrier))
    (i : ℕ) : Prop :=
  letI := D.topology
  ∃ (k : ℕ) (ρ : Fin k → D.CuspidalDatum.{max u v,u}) (h : ∑ t, (ρ t).rank = a)
    (P : ∀ t, SupercuspidalRep.{u,max u v} (F := E.Carrier) (n := (ρ t).rank)),
    (∀ t, (ρ t).IsRepresentedBy (P t)) ∧
      SmoothRep.IsSubquotient A (D.cuspidalProductInduced ρ h P) ∧ k - 1 = i

namespace CuspidalAt

theorem support (s : CuspidalAt.{u,v} D A i) (ha : 0 < a) : SupportAt.{u,v} D A i := by
  let := D.topology
  obtain ⟨k,ρ,h,P,_,hs,rfl⟩ := s
  let S := D.cuspidalShape ρ h
  have hc := glCuspidalTensor p E D a ha S P
  exact ⟨S,FiniteTensor.externalSmoothObject (fun t => (P t).obj),
    SmoothRep.hasFiniteLength_of_isIrreducible hc.1,hc.2.2,hs,rfl⟩

theorem equiv (s : CuspidalAt.{u,v} D A i)
    (f : letI := D.topology; A.representation.Equiv X.representation) :
    CuspidalAt.{u,v} D X i := by
  let := D.topology
  obtain ⟨k,ρ,h,P,hP,hs,rfl⟩ := s
  exact ⟨k,ρ,h,P,hP,hs.of_iso_left (SmoothRep.mkIso f),rfl⟩

theorem rankCast (s : CuspidalAt.{u,v} D A i) (h : a = n) :
    letI := D.topology
    CuspidalAt.{u,v} D ((Derivative.generalLinearRankCast D h).obj A) i := by
  subst n
  exact s

theorem standard {M : D.Multisegment.{max u v,u}} (hA : IsStandardQuotient M A) :
    CuspidalAt.{u,v} D A (supportDegree M) := by
  let := D.topology
  obtain ⟨d,_,hd,rfl,q,hq⟩ := hA
  let L := segmentHeadProductCuspidalQuotient D d hd
  refine ⟨L.length,L.members,L.rank_sum,L.representatives,L.represents,
    SmoothRep.IsQuotient.isSubquotient ⟨L.quotientMap ≫ q,hq.comp L.surjective⟩,?_⟩
  rw [supportDegree, ← L.content_eq]
  simp

theorem ofSupport {s : Multiset D.CuspidalDatum.{max u v,u}} (h : D.IsSupercuspidalSupport A s) :
    CuspidalAt.{u,v} D A (s.card - 1) := by
  let := D.topology
  obtain ⟨k,ρ,rfl,hr,P,hP,_,hs⟩ := h
  exact ⟨k,ρ,hr,P,hP,hs,by simp⟩

open Classification.SegmentHeadDerivativeSupportLengthTwo in
theorem socle (Δ : D.Segment.{max u v,u})
    {U : letI := D.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear Δ.degree E.Carrier)}
    (h : D.IsSegmentSocle Δ U) : CuspidalAt.{u,v} D U (Δ.length - 1) := by
  let := D.topology
  obtain ⟨P,hP,_,f,hf⟩ := h.isSegmentSubrepresentation
  exact ⟨Δ.length,fun t => Δ.member t.val,sum_rank_member E D Δ,memberRep E D Δ P,
    memberRep_represent E D Δ P hP,
    SmoothRep.isSubquotient_iff_exists.mpr ⟨U,SmoothRep.ofHom f,𝟙 _,hf,Function.surjective_id⟩,rfl⟩

open Classification.SegmentHeadDerivativeSupportLengthTwo in
theorem head (Δ : D.Segment.{max u v,u})
    {U : letI := D.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear Δ.degree E.Carrier)}
    (h : D.IsSegmentHead Δ U) : CuspidalAt.{u,v} D U (Δ.length - 1) := by
  let := D.topology
  obtain ⟨P,hP,_,q,hq⟩ := h.isSegmentQuotient
  exact ⟨Δ.length,fun t => Δ.member t.val,sum_rank_member E D Δ,memberRep E D Δ P,
    memberRep_represent E D Δ P hP,SmoothRep.IsQuotient.isSubquotient ⟨SmoothRep.ofHom q,hq⟩,rfl⟩

/-- Concatenate even when one or both of the two induced factors are reducible. -/
theorem product (s : CuspidalAt.{u,v} D A i) (t : CuspidalAt.{u,v} D B j)
    (ha : 0 < a) (hb : 0 < b) : letI := D.topology
    CuspidalAt.{u,v} D ((D.binaryNormalizedProductFunctor a b).obj (A,B)) (i+j+1) := by
  let := D.topology
  obtain ⟨k,ρ,h,P,hP,hs,rfl⟩ := s
  obtain ⟨l,τ,g,Q,hQ,ht,rfl⟩ := t
  have hk : 0 < k := length_pos_of_pos (D.cuspidalShape ρ h) ha
  have hl : 0 < l := length_pos_of_pos (D.cuspidalShape τ g) hb
  let d := BinaryCuspidalSupport.productOccurrenceData ρ τ h g P Q A B hs ht
  let c := d.concatenation
  refine ⟨c.count,c.family,c.rank_sum,c.representatives,c.represents hP hQ,
    ⟨d.subspace,d.kernel,⟨d.occurrenceIso⟩⟩,?_⟩
  rw [c.count_eq]
  omega

end CuspidalAt
end Langlands.Endoscopy.TwistedAubert.GLComplex
