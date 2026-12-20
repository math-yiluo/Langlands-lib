import Langlands.Endoscopy.CoTempered.MixedScalarEnd
import Langlands.Representation.Classification.LinkedSegmentHeadKernel
import Langlands.Representation.Aubert.BinaryProductExactnessProof

/-! # Linked segment heads as inputs to the twisted GL complex -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.GLComplex
open _root_.CategoryTheory Langlands.Classification CoTempered.MixedTransition
universe u v w
set_option maxHeartbeats 1200000

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p}

/-- A finite-length sequence before choices of twisted operators. -/
structure InputSequence (D : E.TopologicalData) (n : ℕ)
    (X Y Z : letI := D.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear n E.Carrier)) where
  finiteX : letI := D.topology; X.HasFiniteLength
  finiteY : letI := D.topology; Y.HasFiniteLength
  finiteZ : letI := D.topology; Z.HasFiniteLength
  i : letI := D.topology; X.representation.IntertwiningMap Y.representation
  q : letI := D.topology; Y.representation.IntertwiningMap Z.representation
  exact : letI := D.topology; SmoothRep.IsShortExact i q

namespace InputSequence
variable {D : E.TopologicalData} {n : ℕ}
    {X Y Z : letI := D.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear n E.Carrier)}

/-- The union and the optional intersection are unlinked by containment. -/
theorem replacement_unlinked {A B U : D.Segment.{max u v,u}}
    {I : Option (D.Segment.{max u v,u})} (h : A.IsUnionIntersectionReplacement B U I) :
    PadicField.TopologicalData.Multisegment.IsUnlinked (↑(U :: I.toList) : D.Multisegment.{max u v,u}) := by
  intro C hC H hH
  cases I with
  | none =>
    simp at hC hH
    subst C H
    exact U.not_isLinked_self
  | some J =>
    have hsub : J.support ⊆ U.support := by
      have hI : J.support = _ := h.2
      rw [hI, h.1]
      exact fun _ h' => Or.inl h'.1
    simp at hC hH
    rcases hC with hC | hC <;> rcases hH with hH | hH <;> subst C <;> subst H
    · exact U.not_isLinked_self
    · exact fun h' => h'.2.1 hsub
    · exact fun h' => h'.1 hsub
    · exact J.not_isLinked_self

/-- The actual sequence for a decreasing linked pair, for any given quotient
map to its Langlands head. The kernel model is the diagonal replacement. -/
theorem linked (d e : D.SegmentProductDatum.{max u v,u} n) (h₂ : d.length = 2)
    (hp : (d.segments ⟨1, by omega⟩).Precedes (d.segments ⟨0, by omega⟩))
    (U : D.Segment.{max u v,u}) (I : Option (D.Segment.{max u v,u}))
    (hUI : (d.segments ⟨0, by omega⟩).IsUnionIntersectionReplacement
      (d.segments ⟨1, by omega⟩) U I)
    (he : e.multisegment = (↑(U :: I.toList) : D.Multisegment.{max u v,u}))
    (hE : e.HasSegmentHeads) (hhead : d.IsLanglandsHead Z) :
    letI := D.topology
    ∀ (q : d.induced.representation.IntertwiningMap Z.representation), Function.Surjective q →
      ∃ s : InputSequence.{u,v} D n e.induced d.induced Z,
        s.q = q ∧ e.induced.IsIrreducible ∧ Z.IsIrreducible ∧ ScalarEnd d.induced.representation := by
  let := D.topology
  intro q hq
  have hn : 0 < n := by
    have : d.length ≤ n := d.shape.length_le
    omega
  have hirr : e.induced.IsIrreducible := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    apply (segmentHeadProductIrreducibility.{u,max u v} E D m e hE).mpr
    rw [he]
    exact replacement_unlinked hUI
  obtain ⟨iso⟩ := linkedSegmentHeadKernel.{u,v} E D n d e h₂ hp U I hUI he hE Z hhead q hq
  let i := (SmoothRep.hom (SmoothRep.subtype d.induced q.ker)).comp iso.symm.toIntertwiningMap
  have hi : Function.Injective i := (SmoothRep.subtype_injective d.induced q.ker).comp
    iso.symm.injective
  have hk : LinearMap.range i.toLinearMap = LinearMap.ker q.toLinearMap := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact (iso.symm x).property
    · intro hy
      obtain ⟨x,hx⟩ := iso.symm.surjective ⟨y,hy⟩
      exact ⟨x,congrArg Subtype.val hx⟩
  have hs : SpehPair.IsStandardQuotient d.multisegment d.induced :=
    ⟨d,hhead.1,hhead.2.1,rfl,𝟙 _,fun y => ⟨y,rfl⟩⟩
  exact ⟨⟨hE.hasFiniteLength hn, hhead.2.1.hasFiniteLength hn,
    SmoothRep.hasFiniteLength_of_isIrreducible hhead.2.2.1, i,q,hi,hq,hk⟩,
    rfl,hirr,hhead.2.2.1,scalarEnd_of_standardQuotient hn hs⟩

/-- Apply normalized parabolic induction with a fixed left factor to both maps. -/
def leftProduct (s : InputSequence.{u,v} D n X Y Z) (a : ℕ) :
    letI := D.topology
    let Φ := D.binaryNormalizedProductFunctor.{u,max u v} a n
    ∀ P : SmoothRep.{0,u,max u v} ℂ (GeneralLinear a E.Carrier), P.HasFiniteLength →
      InputSequence.{u,v} D (a+n) (Φ.obj (P,X)) (Φ.obj (P,Y)) (Φ.obj (P,Z)) := by
  letI := D.topology
  intro Φ P hP
  have hf := Aubert.binaryProduct_preservesFiniteLength.{u,v} E D a n
  exact ⟨hf P X hP s.finiteX, hf P Y hP s.finiteY, hf P Z hP s.finiteZ,
    SmoothRep.hom (Φ.map (CategoryTheory.Prod.mkHom (𝟙 P) (SmoothRep.ofHom s.i))),
    SmoothRep.hom (Φ.map (CategoryTheory.Prod.mkHom (𝟙 P) (SmoothRep.ofHom s.q))),
    (Aubert.binaryProductExactness.{u,v} E D a n).2 ⟨P,hP⟩ ⟨X,s.finiteX⟩ ⟨Y,s.finiteY⟩
      ⟨Z,s.finiteZ⟩ s.i s.q s.exact⟩

/-- Pass to the signed cut complexes with the given compatible operators. -/
def pinned (s : InputSequence.{u,v} D n X Y Z) {F : Type w} [Field F] [Algebra F E.Carrier]
    (σ : E.Carrier ≃ₐ[F] E.Carrier) (hσ : σ * σ = 1) :
    letI := D.topology
    letI := D.valuativeRel
    letI := D.localField
    ∀ (hc : Continuous σ) (S : X ≃ₗ[ℂ] X) (T : Y ≃ₗ[ℂ] Y) (A : Z ≃ₗ[ℂ] Z)
      (hS : ∀ g x, S (X.representation g x) = X.representation (glTwist σ n hσ g) (S x))
      (hT : ∀ g y, T (Y.representation g y) = Y.representation (glTwist σ n hσ g) (T y))
      (hA : ∀ g z, A (Z.representation g z) = Z.representation (glTwist σ n hσ g) (A z)),
      (∀ x, s.i (S x) = T (s.i x)) → (∀ y, s.q (T y) = A (s.q y)) →
      Sequence (GLComplex.pinned.{w,u,v} D σ hσ n hc X s.finiteX S hS)
        (GLComplex.pinned.{w,u,v} D σ hσ n hc Y s.finiteY T hT)
        (GLComplex.pinned.{w,u,v} D σ hσ n hc Z s.finiteZ A hA) := by
  letI := D.topology
  letI := D.valuativeRel
  letI := D.localField
  intro hc S T A hS hT hA hi hq
  exact ⟨s.i,s.q,s.exact.1,s.exact.2.2,s.exact.2.1,rfl,rfl,hi,hq⟩

end InputSequence
end Langlands.Endoscopy.TwistedAubert.GLComplex
