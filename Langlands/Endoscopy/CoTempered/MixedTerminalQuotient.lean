import Langlands.Endoscopy.CoTempered.MixedOrdinarySequence
import Langlands.Endoscopy.CoTempered.MixedExistence
import Langlands.Endoscopy.TwistedAubert.CuspidalReversal
import Langlands.Endoscopy.TwistedAubert.GLMaps
import Langlands.Representation.CuspidalSupport.CuspidalTensorProof
import Langlands.Representation.Smooth.IrreducibleGrothendieckProof

/-! # The signed terminal comparison on a quotient of a cuspidal induction -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.GLComplex
open GeneralLinear Aubert Aubert.ActualCutComplex
universe u v
set_option maxHeartbeats 2200000
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {D : E.TopologicalData}
    {n k : ℕ} (Z X : GLComplex.{u,v} D n)

/-- The inducing list gives a support of exactly its own length. -/
theorem support_word (W : CuspidalWord.{u,v} D n k) (hn : 0 < n) :
    letI := D.topology
    ∀ q : W.induced.representation.IntertwiningMap X.A.representation,
      Function.Surjective q → X.Supported (D.cuspidalShape W.label W.total) := by
  let := D.topology
  intro q hq
  let B := D.cuspidalShape W.label W.total
  let V := fun i => (W.label i).representative
  have hc := CuspidalSupport.glCuspidalTensor p E D n hn B V
  exact ⟨FiniteTensor.externalSmoothObject (fun i => (V i).obj),
    SmoothRep.hasFiniteLength_of_isIrreducible hc.1, hc.2.2,
    SmoothRep.IsQuotient.isSubquotient ⟨SmoothRep.ofHom q,hq⟩⟩

private theorem degree_onto : letI := D.topology
    ∀ q : Z.A.representation.IntertwiningMap X.A.representation, Function.Surjective q →
    ∀ j, Function.Surjective (degreeMap Z X q j) := by
  let := D.topology
  intro q hq j
  let K := SmoothRep.subrepresentation Z.A q.ker
  let i := SmoothRep.hom (SmoothRep.subtype Z.A q.ker)
  have he : i.toLinearMap.range = q.toLinearMap.ker := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact y.property
    · intro h
      exact ⟨⟨x,h⟩,rfl⟩
  let s : InputSequence.{u,v} D n K Z.A X.A :=
    ⟨SmoothRep.IrreducibleGrothendieckProof.subrepresentation_hasFiniteLength Z.finite q.ker,
      Z.finite,X.finite,i,q,SmoothRep.subtype_injective Z.A q.ker,hq,he⟩
  exact s.ordinary_exact.surj j

private theorem map_projection : letI := D.topology
    ∀ (q : Z.A.representation.IntertwiningMap X.A.representation) (m : ℕ) x,
    terminalMap.{u,v} D Z.finite X.finite q m (Z.projection m x) =
      X.projection m (degreeMap Z X q m x) := by
  let := D.topology
  intro q m x
  cases m <;> rfl

/-- Suppose the signed terminal operator of `Z` agrees, up to the indicated
scalar, with `T` on `J`. If every map from `J` to the irreducible ordinary
image of a quotient `X` respects the operators, the same scalar works for `X`. -/
theorem comparison_of_quotient (B : BlockShape n) (hs : X.Supported B) (hθ : Z.θ = X.θ) :
    letI := D.topology
    ∀ (q : Z.A.representation.IntertwiningMap X.A.representation), Function.Surjective q →
    (∀ x, q (Z.T x) = X.T (q x)) →
    ∀ (J Y : SmoothRep.{0,u,max u v} ℂ (GeneralLinear n E.Carrier))
      (T : J ≃ₗ[ℂ] J) (A : Y ≃ₗ[ℂ] Y) (hY : Y.representation.IsIrreducible),
    X.OrdinaryImage Y hY →
    (∀ f : J.representation.IntertwiningMap Y.representation, ∀ y, f (T y) = A (f y)) →
    ∀ (β : ℂ) (e : (Z.last (B.length - 1)).val.representation.Equiv J.representation),
    (∀ x, e (Z.projection (B.length - 1) (Z.traceDiagram.op (B.length - 1) x)) =
      ((-1 : ℂ)^(B.length - 1) * β) • T (e (Z.projection (B.length - 1) x))) →
    X.TerminalComparison Y.representation A β := by
  let := D.topology
  intro q hq hqT J Y T A hY him hcomm β e hop
  obtain ⟨t⟩ := X.last_equiv B hs Y hY him
  let m := B.length - 1
  let g := terminalMap.{u,v} D Z.finite X.finite q m
  let f := t.toIntertwiningMap.comp (g.comp e.symm.toIntertwiningMap)
  have hf (x : Z.traceDiagram.V m) :
      f (e (Z.projection m x)) = t (X.projection m (degreeMap Z X q m x)) := by
    change t (g (e.toLinearEquiv.symm (e.toLinearEquiv (Z.projection m x)))) = _
    rw [LinearEquiv.symm_apply_apply]
    exact congrArg t (map_projection Z X q m x)
  let := hY
  let : Nontrivial Y := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear n E.Carrier))
    Y.representation.asModule
  obtain ⟨y,hy⟩ := exists_ne (0 : Y)
  obtain ⟨w,rfl⟩ := t.surjective y
  obtain ⟨z,rfl⟩ := (X.resolves B hs).2.2 w
  obtain ⟨x,rfl⟩ := degree_onto Z X q hq m z
  refine ⟨B,t.toIntertwiningMap,hs,degreeMap Z X q m x,hy,?_⟩
  change t (X.projection m (X.traceDiagram.op m (degreeMap Z X q m x))) =
    ((-1 : ℂ)^m * β) • A (t (X.projection m (degreeMap Z X q m x)))
  rw [degreeMap_op Z X q hθ hqT, ← hf, ← hf, hop, map_smul, hcomm]

end Langlands.Endoscopy.TwistedAubert.GLComplex
