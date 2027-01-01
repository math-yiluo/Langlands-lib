import Langlands.Endoscopy.SimultaneousTransfer.EllipticTransport
import Langlands.Endoscopy.SimultaneousTransfer.DenseRestriction

/-! # Transport of individual matching solutions in both directions -/
noncomputable section
universe u v v' w
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme HarmonicAnalysis QuotientIntegration
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {X M B : SourceSpace F} {Y V : StableSpace F} {L : SourceLevi X M}
  {n : L.rationalNormalizer} {a : LocalMatching M V} (R : RowLaws.{u}) (coh : X.D.Coherent)

namespace SourceLevi.RowChange
variable {A : LocalMatching M Y} {U : Y.Change V} (h : L.RowChange n A a U)

open private SourceLevi.RowChange.term from Langlands.Endoscopy.SimultaneousTransfer.NormalizerMatching

include h in
/-- Every original strong row admits a partner on the receiving side. -/
theorem partner (p : A.N.rows Y.E) : ∃ q : a.N.rows V.E, U.I.paired Y.E V.E p.val q.val := by
  obtain ⟨y, hy⟩ := V.E.project_surjective (U.I.map (Y.E.project p.val.val))
  have hs : a.N.Strong (V.E.project y) := hy.symm ▸ (h.align.strong _).mp p.property
  exact ⟨⟨⟨y, V.E.regular_of_strong a.N hs⟩, hs⟩, hy.symm,
    A.N.target_regular Y.E.downstairs.isConnectedReductive p.property⟩

include h R in
/-- A paired row sum transforms with the same scalar as stable evaluation. -/
theorem onClass {p : A.N.rows Y.E} {q : a.N.rows V.E} (pq : U.I.paired Y.E V.E p.val q.val)
    (x : M.tests.Q) :
    a.rows.onClass q (L.weylAction coh (QuotientGroup.mk n) x) =
      (U.C.weight p.val.val q.val.val : ℂ) * A.rows.onClass p x := by
  obtain ⟨e, z, hz⟩ := L.normalizerEquiv n (A.support_classes p) (a.support_classes q)
    (h.align.locus pq)
  change a.rows.onClass q ((L.normalizerChart n).act coh x) = _
  rw [Matching.onClass, Matching.onClass, Finsupp.linearCombination_apply,
    Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, LinearMap.sum_apply,
    LinearMap.sum_apply, ← Finset.sum_attach, ← Finset.sum_attach (A.rows.coeff p).support,
    Finset.mul_sum]
  apply Fintype.sum_equiv e
  intro j
  obtain ⟨ev, c⟩ := SourceLevi.RowChange.term h R coh pq (e j) j (z j) (hz j)
  rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ev x, c]
  ring

include h in
theorem solves_iff (x : M.tests.Q) (y : Y.tests.Q) :
    A.rows.Solves x y ↔ a.rows.Solves (L.weylAction coh (QuotientGroup.mk n) x)
      (U.equiv R.toDescentLaws y) := by
  constructor
  · intro sol q
    obtain ⟨p, pq⟩ := h.paired q
    rw [U.eval _ _ _ pq, h.onClass R coh (p := p) (q := q) pq, sol p]
  · intro sol p
    obtain ⟨q, pq⟩ := h.partner p
    have he := sol q
    rw [U.eval _ _ _ pq, h.onClass R coh (p := p) (q := q) pq] at he
    exact mul_left_cancel₀ (Units.ne_zero _) he

end SourceLevi.RowChange

namespace SourceLevi.Transporter
variable {s : M = B} {A : LocalMatching B Y} {P : Symmetries Y}
  {E : a.Automorphisms.{u,v}} {lifts : E.Lifts L}
  (T : Transporter.{u,v,v'} L s n A a P E lifts)

theorem solves_iff (x : B.tests.Q) (y : Y.tests.Q) :
    A.rows.Solves x y ↔ a.rows.Solves
      (L.weylAction coh (QuotientGroup.mk n) ((SourceSpace.relabel s).symm x))
      (T.compare.change.equiv R.toDescentLaws y) := by
  cases s
  exact T.compare.rows.solves_iff R coh x y

end SourceLevi.Transporter

namespace LocalFamily.Transitions
variable {Z H : LocalFamily.{u,w} F} {D : Z.Transitions.{u,v,w}}
  {p : Z.Proper} {G : D.family.Grading} {s : Z.X.D.Coherent}

/-- Each elliptic coordinate and the corresponding pair coordinate have
the same matching equations after transporting source and target. -/
def LeviCosets.SolutionComparison (C : D.LeviCosets R s G p H) : Prop :=
  ∀ e x y, (H.main e).rows.Solves x y ↔
    (Z.lower p (C.orbit e).val (C.orbit e).property).rows.Solves
      ((Z.sourceLevi p).weylAction s (C.rep e) (C.source.symm x)) (C.align e y)

theorem EllipticTransport.solutionComparison {A : D.family.LeviTowers}
    (T : EllipticTransport.{u,v,w,v'} D p H A) (src : A.SourceCharts)
    (hp : p ∈ A.reps) (cm : H.X.D.Coherent) :
    ((T.charts R s).cosets leviSemisimpleDescent src hp cm).SolutionComparison R :=
  fun e x y => (T.transporter e).solves_iff R s x y

end LocalFamily.Transitions
end Langlands.Endoscopy.SimultaneousTransfer
