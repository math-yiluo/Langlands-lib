import Langlands.Endoscopy.CoTempered.MixedLinked
import Langlands.Representation.Classification.TwoSupercuspidalBinaryProductBridge
import Langlands.Representation.Classification.BernsteinUnitaryProductIrreducibilityProof
import Langlands.Representation.Classification.OrderedMultisegmentHeadReduction
import Langlands.Representation.Classification.TwoSupercuspidalAdjacentReducibilityProof

/-! # The mixed sequence with an additional tempered factor -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.GLComplex
open _root_.CategoryTheory Langlands.Classification CoTempered.MixedTransition
open Langlands.Classification.SpehPair Langlands.Classification.SegmentCenter
universe u v
set_option maxHeartbeats 1400000

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {D : E.TopologicalData} {n a : ℕ}
    {P : letI := D.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear a E.Carrier)}
    {X Y Z : letI := D.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear n E.Carrier)}

/-- The original short exact sequence together with the representation-theoretic
properties giving a nonsplit extension. -/
structure Original (D : E.TopologicalData) (n : ℕ)
    (X Y Z : letI := D.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear n E.Carrier))
    extends InputSequence.{u,v} D n X Y Z where
  simpleX : letI := D.topology; X.IsIrreducible
  simpleZ : letI := D.topology; Z.IsIrreducible
  scalar : letI := D.topology; ScalarEnd Y.representation

namespace Original

/-- The given maps, with nonsplitting deduced from scalar endomorphisms. -/
def extension (s : Original.{u,v} D n X Y Z) : letI := D.topology
    Extension X.representation Y.representation Z.representation :=
  letI := D.topology
  extensionOfScalarEnd s.i s.q ⟨s.exact.1,s.exact.2.2,s.exact.2.1⟩ s.simpleX s.simpleZ s.scalar

/-- A centered Speh head is already unitary without twisting. -/
theorem unitary_speh {Γ : D.Segment.{max u v,u}} (hc : HasCenter Γ 0)
    {k : ℕ} (hk : 0 < k) (hn : 0 < n) (h : (spehSegmentMultisegment Γ k).IsLanglandsHead X) :
    letI := D.topology; IsUnitarizable X.representation := by
  let := D.topology
  have hu := (segmentFactor_isUnitarizable_of_hasCenter hc hk hn h).2
  rw [neg_zero] at hu
  exact (isUnitarizable_iff_of_equiv (SmoothRep.equivOfIso (segmentFactorZeroIso E D X))).mp hu

/-- Products of segment heads at center zero are irreducible and unitarizable. -/
theorem centered (d : D.SegmentProductDatum.{max u v,u} n) (hh : d.HasSegmentHeads)
    (hc : ∀ Γ ∈ d.multisegment, HasCenter Γ 0) :
    letI := D.topology; d.induced.IsIrreducible ∧ IsUnitarizable d.induced.representation := by
  let := D.topology
  apply bernsteinUnitaryProductIrreducibility.{u,v} E D n d.shape d.blocks
  intro i
  have hc' := hc (d.segments i) (Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩))
  refine ⟨(hh i).isIrreducible, unitary_speh hc' (Nat.zero_lt_succ 0) (d.segments i).degree_pos ?_⟩
  refine ⟨singleDatum (d.segments i) (d.blocks i), ?_, singleDatum_isPrecedenceOrdered _ _,
    fun _ => hh i, ?_⟩
  · rw [singleDatum_multisegment]
    simp [spehSegmentMultisegment, List.ofFn_succ]
  · exact IsIrreducibleHead.of_equiv (SmoothRep.equivOfIso (singleDatumInducedIso _ _)).symm
      (isIrreducibleHead_self _ (hh i).isIrreducible)

/-- A centered product presenting a Langlands head coincides with that head. -/
theorem centered_head {A : D.Multisegment.{max u v,u}} (hP : A.IsLanglandsHead P)
    (hc : ∀ Γ ∈ A, HasCenter Γ 0) :
    letI := D.topology; P.IsIrreducible ∧ IsUnitarizable P.representation := by
  let := D.topology
  obtain ⟨d,rfl,_,hh,h⟩ := hP
  obtain ⟨hi,hu⟩ := centered d hh hc
  obtain ⟨e⟩ := h.nonempty_equiv_of_quotient hi (Representation.IntertwiningMap.id _) (fun x => ⟨x,rfl⟩)
  exact ⟨h.1,(isUnitarizable_iff_of_equiv e).mp hu⟩

private theorem binary_eq (ha : 0 < a) (hn : 0 < n)
    (P : letI := D.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear a E.Carrier))
    (X : letI := D.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear n E.Carrier)) :
    letI := D.topology
    (D.binaryNormalizedProductFunctor a n).obj (P,X) = SpehPair.prod D ha hn P X := by
  let := D.topology
  rw [BinaryProductBridge.binaryNormalizedProductFunctor_obj_eq_twoBlocks E D ha hn]
  unfold SpehPair.prod
  apply congrArg (D.normalizedProductInductionFunctor (Shahidi.twoBlocks a n ha hn)).obj
  funext i
  fin_cases i <;> rfl

private theorem product_simple (ha : 0 < a) (hn : 0 < n) :
    letI := D.topology
    P.IsIrreducible → IsUnitarizable P.representation → X.IsIrreducible →
      IsUnitarizable X.representation → ((D.binaryNormalizedProductFunctor a n).obj (P,X)).IsIrreducible := by
  let := D.topology
  intro hp up hx ux
  rw [binary_eq ha hn]
  apply (bernsteinUnitaryProductIrreducibility.{u,v} E D (a+n) (Shahidi.twoBlocks a n ha hn)
    (Parabolic.pairSmoothFamily D P X) ?_).1
  intro i
  fin_cases i
  · exact ⟨hp,up⟩
  · exact ⟨hx,ux⟩

/-- The centered left factor cannot precede a segment in the length-two
Speh multisegment, so the concatenated product supplies a standard cover. -/
theorem standard_middle (ha : 0 < a) (hn : 0 < n)
    {A : D.Multisegment.{max u v,u}} (hP : A.IsLanglandsHead P)
    (hc : ∀ Γ ∈ A, HasCenter Γ 0) {Γ : D.Segment.{max u v,u}} (hΓ : HasCenter Γ 0)
    (hY : IsStandardQuotient (spehSegmentMultisegment Γ 2) Y) :
    letI := D.topology
    IsStandardQuotient (A + spehSegmentMultisegment Γ 2)
      ((D.binaryNormalizedProductFunctor a n).obj (P,Y)) := by
  let := D.topology
  rw [binary_eq ha hn]
  apply IsStandardQuotient.prod ha hn (isStandardQuotient_of_isLanglandsHead hP) hY
  intro B hB C hC
  obtain ⟨i,_,hi⟩ := SpehPair.HasCenter.of_mem_spehSegmentMultisegment hΓ hC
  apply HasCenter.not_precedes_of_lt (hc B hB) hi
  have : (0 : ℝ) ≤ i := by positivity
  norm_num
  linarith

/-- Adjoin the centered factor to the sequence of the linked pair. All maps
are the actual images of the original maps under normalized induction. -/
def withTempered (ha : 0 < a) (hn : 0 < n)
    {A : D.Multisegment.{max u v,u}} (hP : A.IsLanglandsHead P)
    (hc : ∀ Γ ∈ A, HasCenter Γ 0) {Γ : D.Segment.{max u v,u}} (hΓ : HasCenter Γ 0)
    (d e : D.SegmentProductDatum.{max u v,u} n)
    (hd : d.multisegment = spehSegmentMultisegment Γ 2) (hZ : d.IsLanglandsHead Z)
    (he : e.HasSegmentHeads) (hec : ∀ B ∈ e.multisegment, HasCenter B 0)
    (s : InputSequence.{u,v} D n e.induced d.induced Z) :
    letI := D.topology
    let Φ := D.binaryNormalizedProductFunctor.{u,max u v} a n
    Original.{u,v} D (a+n) (Φ.obj (P,e.induced)) (Φ.obj (P,d.induced)) (Φ.obj (P,Z)) := by
  letI := D.topology
  have hpu := centered_head hP hc
  have hxu := centered e he hec
  have hzu := unitary_speh hΓ (by decide : 0 < 2) hn (X := Z) ⟨d,hd,hZ⟩
  have hY : IsStandardQuotient (spehSegmentMultisegment Γ 2) d.induced :=
    ⟨d,hZ.1,hZ.2.1,hd,𝟙 _,fun y => ⟨y,rfl⟩⟩
  exact ⟨s.leftProduct a P (SmoothRep.hasFiniteLength_of_isIrreducible hpu.1),
    product_simple ha hn hpu.1 hpu.2 hxu.1 hxu.2,
    product_simple ha hn hpu.1 hpu.2 hZ.2.2.1 hzu,
    scalarEnd_of_standardQuotient (by omega : 0 < a+n) (standard_middle ha hn hP hc hΓ hY)⟩

end Original
end Langlands.Endoscopy.TwistedAubert.GLComplex
