import Langlands.Endoscopy.CoTempered.MixedTerminal
import Langlands.Representation.Classification.SegmentHeadProductCuspidalQuotient
import Langlands.Representation.Classification.SpehPairStandard
import Langlands.Representation.Classification.SpehSegmentParameters
import Langlands.Representation.CuspidalSupport.CuspidalTensorProof

/-! # The support degree of the mixed standard module and its quotients -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.GLComplex
open GeneralLinear PadicField.TopologicalData Classification Classification.SpehPair
open CoTempered CoTempered.MixedTransition BaseChange _root_.CategoryTheory
universe u v t a c
set_option maxHeartbeats 1400000

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {D : E.TopologicalData} {n : ℕ}
  {X Y Z : GLComplex.{u,v} D n} {M : D.Multisegment.{max u v,u}}

/-- The cut degree specified by the cuspidal occurrences of a multisegment. -/
def supportDegree (M : D.Multisegment.{v,u}) : ℕ := M.cuspidalContent.card - 1

theorem support_of_standard (hn : 0 < n) (h : IsStandardQuotient M Y.A) :
    ∃ B, Y.Supported B ∧ B.length = M.cuspidalContent.card := by
  let := D.topology
  obtain ⟨d,_,hd,rfl,q,hq⟩ := h
  let L := segmentHeadProductCuspidalQuotient D d hd
  let B := D.cuspidalShape L.members L.rank_sum
  have hc := CuspidalSupport.glCuspidalTensor p E D n hn B L.representatives
  refine ⟨B, ⟨FiniteTensor.externalSmoothObject (fun i => (L.representatives i).obj),
    SmoothRep.hasFiniteLength_of_isIrreducible hc.1, hc.2.2,
    SmoothRep.IsQuotient.isSubquotient ⟨L.quotientMap ≫ q, ?_⟩⟩, ?_⟩
  · exact hq.comp L.surjective
  · change L.length = _
    rw [← L.content_eq]
    simp

theorem speh_card (Γ : D.Segment.{v,u}) (k : ℕ) :
    (spehSegmentMultisegment Γ k).cuspidalContent.card = k * Γ.length := by
  have h (a : D.Multisegment.{v,u}) : a.cuspidalContent.card = (a.map Segment.length).sum := by
    induction a using Multiset.induction_on with
    | empty => simp
    | cons Δ a ih => simp [ih]
  rw [h]
  simp [spehSegmentMultisegment, List.map_ofFn, List.sum_ofFn, Segment.twist]

theorem supportDegree_pair (Γ : D.Segment.{v,u}) :
    supportDegree (spehSegmentMultisegment Γ 2) = 2 * Γ.length - 1 := by
  rw [supportDegree, speh_card]

theorem supportDegree_family (P : D.Multisegment.{v,u}) (Γ : D.Segment.{v,u}) :
    supportDegree (P + spehSegmentMultisegment Γ 2) =
      P.cuspidalContent.card + 2 * Γ.length - 1 := by
  rw [supportDegree, Multisegment.cuspidalContent_add, Multiset.card_add, speh_card]

variable {F : Type t} [Field F] [Algebra F E.Carrier]

/-- For a standard quotient the two comparisons can be applied in the
degree calculated from the multisegment of the standard module. -/
theorem Sequence.signedOfStandard (s : Sequence X Y Z)
    (σ : E.Carrier ≃ₐ[F] E.Carrier) (hσ : σ * σ = 1)
    (hn : 0 < n) (hY : IsStandardQuotient M Y.A) :
    letI := D.topology
    Y.θ.toMulEquiv = glTwist σ n hσ →
    X.A.representation.IsIrreducible → Z.A.representation.IsIrreducible →
    ScalarEnd (Y.last (supportDegree M)).val.representation →
    ∀ (U : SmoothRep.{0,u,a} ℂ (GeneralLinear n E.Carrier))
      (W : SmoothRep.{0,u,c} ℂ (GeneralLinear n E.Carrier)),
      U.representation.IsIrreducible → W.representation.IsIrreducible →
    ∀ (S : U ≃ₗ[ℂ] U) (A : W ≃ₗ[ℂ] W),
      (∀ g u, S (U.representation g u) = U.representation (glTwist σ n hσ g) (S u)) →
      (∀ g w, A (W.representation g w) = W.representation (glTwist σ n hσ g) (A w)) →
    ∀ (r β : ℂ), X.TerminalComparison U.representation S r →
      Z.TerminalComparison W.representation A β →
      ∃ e : Extension U.representation (Y.last (supportDegree M)).val.representation W.representation,
        Nonempty (MixedOperators.Signed e (glTwist σ n hσ) r β S A) := by
  let := D.topology
  obtain ⟨B,hB,hcard⟩ := support_of_standard hn hY
  rw [supportDegree, ← hcard]
  exact s.signedOfComparisons σ hσ hB

end Langlands.Endoscopy.TwistedAubert.GLComplex
