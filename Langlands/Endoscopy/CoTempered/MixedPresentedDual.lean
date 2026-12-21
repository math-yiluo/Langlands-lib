import Langlands.Endoscopy.CoTempered.MixedCuspidal
import Langlands.Endoscopy.CoTempered.MixedReturn
import Langlands.Representation.Classification.SegmentConstituentRealTwistCompatibilityProof

/-! # Two-way terminal comparisons for opposite products -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.GLComplex
open GeneralLinear Classification Aubert.ActualCutComplex Langlands.Derivative
universe u v
set_option maxHeartbeats 1400000

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {D : E.TopologicalData}
    {a b n i j k l : ℕ}
    {A X U V : letI := D.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear a E.Carrier)}
    {B Y : letI := D.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear b E.Carrier)}

private theorem cast_twice (f : a = b) (g : b = n) : letI := D.topology
    (generalLinearRankCast D g).obj ((generalLinearRankCast D f).obj A) =
      (generalLinearRankCast D (f.trans g)).obj A := by
  subst b n
  rfl

/-- Compare the two product orders in a common ambient rank. -/
theorem DualAt.productCast (op : TerminalProductStatement.{u,v}) (ha : 0 < a) (hb : 0 < b)
    (f : a+b = n) (g : b+a = n)
    (sA : SupportAt.{u,v} D A i) (sB : SupportAt.{u,v} D B j)
    (eA : DualAt.{u,v} D A X i) (eB : DualAt.{u,v} D B Y j) : letI := D.topology
    DualAt.{u,v} D ((generalLinearRankCast D f).obj
      ((D.binaryNormalizedProductFunctor a b).obj (A,B)))
      ((generalLinearRankCast D g).obj
        ((D.binaryNormalizedProductFunctor b a).obj (Y,X))) (i+j+1) := by
  let := D.topology
  have p := DualAt.product.{u,v} (D := D) (A := A) (B := B) (X := X) (Y := Y)
    op ha hb sA sB eA eB
  have h := DualAt.rankCast.{u,v} p g
  rw [← cast_twice (D := D) (A := (D.binaryNormalizedProductFunctor a b).obj (A,B))
    (Nat.add_comm a b) g]
  exact h

/-- A terminal comparison in both directions, with explicit cuspidal
presentations so the comparison can be used in another induction. -/
structure PresentedDual (D : E.TopologicalData) {a : ℕ}
    (A X : letI := D.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear a E.Carrier))
    (i j : ℕ) : Prop where
  source : CuspidalAt.{u,v} D A i
  target : CuspidalAt.{u,v} D X j
  forward : DualAt.{u,v} D A X i
  backward : DualAt.{u,v} D X A j

namespace PresentedDual

theorem dualPair (s : PresentedDual.{u,v} D A X i j) (ha : 0 < a) :
    DualPair.{u,v} D A X i j :=
  ⟨s.source.support ha,s.target.support ha,s.forward,s.backward⟩

theorem ofIrreducible (ha : 0 < a) (s : CuspidalAt.{u,v} D A i) (t : CuspidalAt.{u,v} D X j)
    (hA : letI := D.topology; A.IsIrreducible) (hX : letI := D.topology; X.IsIrreducible)
    (h : DualAt.{u,v} D A X i) : PresentedDual.{u,v} D A X i j :=
  ⟨s,t,h,h.reverse ha (s.support ha) (t.support ha) hA hX⟩

theorem equiv (s : PresentedDual.{u,v} D A X i j)
    (f : letI := D.topology; U.representation.Equiv A.representation)
    (g : letI := D.topology; X.representation.Equiv V.representation) :
    PresentedDual.{u,v} D U V i j :=
  ⟨s.source.equiv f.symm,s.target.equiv g,(s.forward.sourceEquiv f).equiv g,
    (s.backward.sourceEquiv g.symm).equiv f.symm⟩

theorem rankCast (s : PresentedDual.{u,v} D A X i j) (e : a = n) : letI := D.topology
    PresentedDual.{u,v} D ((generalLinearRankCast D e).obj A)
      ((generalLinearRankCast D e).obj X) i j := by
  subst n
  exact s

/-- Exchange a segment head with its socle after any common real shift. -/
theorem segment (Δ : D.Segment.{max u v,u})
    {P Q : letI := D.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear Δ.degree E.Carrier)}
    (hP : D.IsSegmentHead Δ P) (hQ : D.IsSegmentSocle Δ Q) (t : ℝ) : letI := D.topology
    PresentedDual.{u,v} D (D.segmentFactor P t) (D.segmentFactor Q t)
      (Δ.length - 1) (Δ.length - 1) := by
  let := D.topology
  have hp := (segmentConstituentRealTwistCompatibility E D Δ t P).2.1.mp hP
  have hq := (segmentConstituentRealTwistCompatibility E D Δ t Q).1.mp hQ
  have d := DualPair.segment (Δ.twist t) hq hp
  exact ⟨CuspidalAt.head (Δ.twist t) hp,CuspidalAt.socle (Δ.twist t) hq,d.backward,d.forward⟩

/-- Opposite induction twice, with no irreducibility requirement on either
product and independent support degrees on the two sides. -/
theorem product (s : PresentedDual.{u,v} D A X i j) (t : PresentedDual.{u,v} D B Y k l)
    (op : TerminalProductStatement.{u,v}) (ha : 0 < a) (hb : 0 < b)
    (f : a+b = n) (g : b+a = n) : letI := D.topology
    PresentedDual.{u,v} D ((generalLinearRankCast D f).obj
      ((D.binaryNormalizedProductFunctor a b).obj (A,B)))
      ((generalLinearRankCast D g).obj
        ((D.binaryNormalizedProductFunctor b a).obj (Y,X))) (i+k+1) (l+j+1) := by
  let := D.topology
  refine ⟨(s.source.product t.source ha hb).rankCast f,(t.target.product s.target hb ha).rankCast g,
    ?_,?_⟩
  · exact DualAt.productCast.{u,v} (D := D) (A := A) (B := B) (X := X) (Y := Y)
      op ha hb f g (s.source.support ha) (t.source.support hb) s.forward t.forward
  · exact DualAt.productCast.{u,v} (D := D) (A := Y) (B := X) (X := B) (Y := A)
      op hb ha g f (t.target.support hb) (s.target.support ha) t.backward s.backward

end PresentedDual
end Langlands.Endoscopy.TwistedAubert.GLComplex
