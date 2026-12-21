import Langlands.Endoscopy.CoTempered.MixedFamilyModels
import Langlands.Endoscopy.CoTempered.MixedOrdinarySequence
import Langlands.Representation.Classification.MultisegmentHeadExistenceProof

/-! # From a segment and its socle to the two original models -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedOperators
open GeneralLinear Langlands.Classification Langlands.Derivative
open Aubert.ActualCutComplex TwistedAubert TwistedAubert.GLComplex
open Langlands.LocalFactor CommonClosure PadicField.TopologicalData
open Langlands.Classification.SegmentCenter Langlands.Classification.SpehPair
universe u v
set_option maxHeartbeats 1800000

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {a b n e : ℕ}

/-- A segment, its head, and the identification of the given base with a
socle of the same segment after transport to the segment degree. -/
structure SegmentRow (B : MixedSign.Space.{u,max u v} F E e) where
  seg : (fieldData F E).Segment.{max u v,u}
  rep : MixedSign.Space.{u,max u v} F E seg.degree
  head : (fieldData F E).IsSegmentHead seg rep
  rank : e = seg.degree
  socle : letI := (fieldData F E).topology
    (fieldData F E).IsSegmentSocle seg ((generalLinearRankCast (fieldData F E) rank).obj B)

namespace SegmentRow
variable {B : MixedSign.Space.{u,max u v} F E e} (g : SegmentRow.{u,v} B) (h₀ : e+e = b)

/-- Choose a length-two Speh head of the segment. -/
private theorem exists_quotient :
    ∃ R : MixedSign.Space.{u,max u v} F E (2 * g.seg.degree),
      (spehSegmentMultisegment g.seg 2).IsLanglandsHead R := by
  rw [← spehSegmentMultisegment_degree g.seg 2]
  exact multisegmentHeadExistence.{u,v} _ (fieldData F E) _

def quotient := g.exists_quotient.choose

theorem langlands : (spehSegmentMultisegment g.seg 2).IsLanglandsHead g.quotient :=
  g.exists_quotient.choose_spec

/-- The linked sequence at its natural rank. -/
def linked : Original.{u,v} (fieldData F E) (2 * g.seg.degree) (Diagonal.datum g.seg).induced
    (Diagonal.pair g.seg g.rep).induced g.quotient := by
  let := (fieldData F E).topology
  have h := (Diagonal.head g.seg g.rep g.head g.langlands).2.2.2
  exact (Diagonal.original g.seg g.rep g.head g.langlands h.choose h.choose_spec.1).choose

include h₀ in
theorem twice : 2 * g.seg.degree = b := by rw [two_mul,← g.rank,h₀]

abbrev kernel := letI := (fieldData F E).topology
  (generalLinearRankCast (fieldData F E) (g.twice h₀)).obj (Diagonal.datum g.seg).induced

abbrev middle := letI := (fieldData F E).topology
  (generalLinearRankCast (fieldData F E) (g.twice h₀)).obj (Diagonal.pair g.seg g.rep).induced

abbrev original := g.linked.rankCast (g.twice h₀)

theorem standard : IsStandardQuotient (spehSegmentMultisegment g.seg 2) (g.middle h₀) := by
  have h := g.twice h₀
  subst h
  exact Diagonal.standard_pair g.seg g.rep g.head g.langlands

theorem presented (op : TerminalProductStatement.{u,v}) (he : 0 < e) :
    let k := supportDegree (spehSegmentMultisegment g.seg 2)
    PresentedDual.{u,v} (fieldData F E) (g.middle h₀) (halfPair he h₀ B) k k :=
  presentedHalfPair.{u,v} op g.seg g.rep g.head he h₀ B g.rank (g.twice h₀) g.socle

theorem support (hb : 0 < b) : SupportAt.{u,v} (fieldData F E) (g.kernel h₀)
    (supportDegree (spehSegmentMultisegment g.seg 2)) :=
  (g.original h₀).toInputSequence.supportLeft (SupportAt.standard.{u,v} hb (g.standard h₀)).1

variable (op : TerminalProductStatement.{u,v}) (he : 0 < e) (ha : 0 < a) (hb : 0 < b)
    (h : a+b = n) (f : b+a = n) {P H : MixedSign.Space.{u,max u v} F E a}
    {Q : MixedSign.Space.{u,max u v} F E b} {M : (fieldData F E).Multisegment.{max u v,u}}
    (hc : HasCenter g.seg 0) (hP : M.IsLanglandsHead P) (hM : ∀ C ∈ M, HasCenter C 0)

abbrev familySequence := originalFamily.{u,v} (A := g.middle h₀) (X := g.kernel h₀)
  g.seg g.rep hc g.head g.langlands ha hP hM
  (g.twice h₀) f g.linked

include ha hc hP hM in
theorem standardProduct : IsStandardQuotient (M + spehSegmentMultisegment g.seg 2)
    (rightModel f (g.middle h₀) P) :=
  standardFamily.{u,v} g.seg g.rep hc g.head g.langlands ha hP hM (g.twice h₀) f

include op hP in
/-- Simultaneous comparison for the family and construction of the isolated
injection used to specify its inclusion. -/
theorem comparisons {l : ℕ}
    (t : PresentedDual.{u,v} (fieldData F E) P H (supportDegree M) l)
    (x : DualAt.{u,v} (fieldData F E) (g.kernel h₀) Q
      (supportDegree (spehSegmentMultisegment g.seg 2))) : letI := (fieldData F E).topology
    let m := supportDegree (M + spehSegmentMultisegment g.seg 2)
    DualPair.{u,v} (fieldData F E) (rightModel f (g.middle h₀) P)
        (pairModel ha hb h H (halfPair he h₀ B) 0 0) m
        (l + supportDegree (spehSegmentMultisegment g.seg 2) + 1) ∧
      DualAt.{u,v} (fieldData F E) (rightModel f (g.kernel h₀) P) (pairModel ha hb h H Q 0 0) m ∧
      ∃ j : Q.representation.IntertwiningMap (halfPair he h₀ B).representation,
        Function.Injective j := by
  let := (fieldData F E).topology
  have y := g.presented h₀ op he
  have s := (g.original h₀).toInputSequence
  have z := familyModels.{u,v} (F := F) (E := E) g.seg op ha hb h f hP t s x y
  exact ⟨z.1,z.2,s.embedding hb (y.source.support hb) x y.forward⟩

end SegmentRow
end Langlands.Endoscopy.CoTempered.MixedOperators
