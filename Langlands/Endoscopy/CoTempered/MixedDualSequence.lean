import Langlands.Endoscopy.CoTempered.MixedReturn
import Langlands.Endoscopy.CoTempered.MixedInvolution
import Langlands.Endoscopy.CoTempered.MixedArthurImage
import Langlands.Endoscopy.CoTempered.MixedPrescribed

/-! # The actual dual short exact sequence and its signed action -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.GLComplex
open _root_.CategoryTheory CoTempered CoTempered.MixedTransition BaseChange
open Langlands.Classification.SpehPair Aubert.ActualCutComplex
universe u v t
set_option maxHeartbeats 1200000

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {D : E.TopologicalData} {n k l : ℕ}
    {X Y Z : GLComplex.{u,v} D n} {F : Type t} [Field F] [Algebra F E.Carrier]
    {U V W : letI := D.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear n E.Carrier)}

/-- A choice of identification with the specified terminal model. -/
def DualAt.model (h : DualAt.{u,v} D X.A U k) : letI := D.topology
    (X.last k).val.representation.Equiv U.representation :=
  letI := D.topology
  h.choose_spec.some

theorem DualAt.finiteTarget (h : DualAt.{u,v} D U V k) : letI := D.topology
    V.HasFiniteLength := by
  let := D.topology
  obtain ⟨hU,⟨f⟩⟩ := h
  exact Derivative.hasFiniteLength_of_equiv f (terminalObject.{u,v} E D U hU k).property

theorem DualAt.resolves (h : DualAt.{u,v} D X.A U k) (s : SupportAt.{u,v} D X.A k) :
    letI := D.topology
    X.traceDiagram.Resolves k (h.model.toIntertwiningMap.comp (X.projection k)) := by
  let := D.topology
  obtain ⟨B,σ,hσ,hqc,hsub,rfl⟩ := s
  obtain ⟨he,hk,hq⟩ := X.resolves B ⟨σ,hσ,hqc,hsub⟩
  refine ⟨he,hk.trans ?_, h.model.surjective.comp hq⟩
  ext x
  change X.projection _ x = 0 ↔ h.model (X.projection _ x) = 0
  rw [← map_zero h.model]
  exact ⟨congrArg h.model,fun e => h.model.injective e⟩

theorem TerminalComparison.dualAt (s : SupportAt.{u,v} D X.A k)
    (hn : 0 < n) (hX : letI := D.topology; X.A.IsIrreducible)
    (hU : letI := D.topology; U.IsIrreducible)
    {S : U ≃ₗ[ℂ] U} {r : ℂ} (h : X.TerminalComparison (action D U) S r) :
    DualAt.{u,v} D X.A U k := by
  let := D.topology
  exact (s.dualAt_iff hn X.finite hU).mpr (TerminalComparison.ordinaryImage hX U hU S r h)

namespace InputSequence
variable {P Q R : letI := D.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear n E.Carrier)}

theorem supportLeft (s : InputSequence.{u,v} D n P Q R) (h : SupportAt.{u,v} D Q k) :
    SupportAt.{u,v} D P k := by
  let := D.topology
  exact h.ofSubquotient (SmoothRep.isSubquotient_iff_exists.mpr
    ⟨P,SmoothRep.ofHom s.i,𝟙 _,s.exact.1,Function.surjective_id⟩)

theorem supportRight (s : InputSequence.{u,v} D n P Q R) (h : SupportAt.{u,v} D Q k) :
    SupportAt.{u,v} D R k := by
  let := D.topology
  exact h.ofSubquotient (SmoothRep.IsQuotient.isSubquotient ⟨SmoothRep.ofHom s.q,s.exact.2.1⟩)

end InputSequence

namespace Sequence

/-- Forget the intertwining operators and retain the given short exact sequence. -/
def inputs (s : Sequence X Y Z) : InputSequence.{u,v} D n X.A Y.A Z.A :=
  letI := D.topology
  ⟨X.finite,Y.finite,Z.finite,s.i,s.q,s.inj,s.surj,s.ker⟩

/-- Apply the cut resolution to the three terms and use the chosen models.
The maps on both sides are induced by the original chain maps. -/
def outputs (s : Sequence X Y Z) (hy : SupportAt.{u,v} D Y.A k)
    (x : DualAt.{u,v} D X.A U k) (y : DualAt.{u,v} D Y.A V k) (z : DualAt.{u,v} D Z.A W k) :
    InputSequence.{u,v} D n U V W := by
  letI := D.topology
  have hx := x.resolves (s.inputs.supportLeft hy)
  have hm := y.resolves hy
  have hz := z.resolves (s.inputs.supportRight hy)
  have h := s.exact.induced hx hm hz
  exact ⟨x.finiteTarget,y.finiteTarget,z.finiteTarget,_,_,h.1,h.2.2,h.2.1⟩

/-- Construct a nonsplit extension on the chosen models. The middle comparison
in both directions can be applied to a reducible standard module. -/
def dualExtension (s : Sequence X Y Z) (hn : 0 < n)
    (hX : letI := D.topology; X.A.IsIrreducible) (hZ : letI := D.topology; Z.A.IsIrreducible)
    (hY : letI := D.topology; ScalarEnd Y.A.representation)
    (hU : letI := D.topology; U.IsIrreducible)
    (x : DualAt.{u,v} D X.A U k) (y : DualPair.{u,v} D Y.A V k l)
    (z : DualAt.{u,v} D Z.A W k) : letI := D.topology
    Extension U.representation V.representation W.representation := by
  letI := D.topology
  let t := s.outputs y.source x y.forward z
  let o : Original.{u,v} D n X.A Y.A Z.A := ⟨s.inputs,hX,hZ,hY⟩
  have hx := x.reverse hn (s.inputs.supportLeft y.source) (t.supportLeft y.target) hX hU
  exact o.extensionOfReturn hx y.backward t

/-- Given the two terminal scalar comparisons and the ordinary comparisons
for the middle, obtain a nonsplit sequence with its actual signed operator. -/
theorem signedDual (s : Sequence X Y Z) (σ : E.Carrier ≃ₐ[F] E.Carrier) (hσ : σ * σ = 1)
    {M : D.Multisegment.{max u v,u}} (hn : 0 < n) (hY : IsStandardQuotient M Y.A)
    (y : DualPair.{u,v} D Y.A V (supportDegree M) l) : letI := D.topology
    Y.θ.toMulEquiv = glTwist σ n hσ → X.A.IsIrreducible → Z.A.IsIrreducible →
    U.IsIrreducible → W.IsIrreducible →
    ∀ (S : U ≃ₗ[ℂ] U) (A : W ≃ₗ[ℂ] W),
      (∀ g u, S (U.representation g u) = U.representation (glTwist σ n hσ g) (S u)) →
      (∀ g w, A (W.representation g w) = W.representation (glTwist σ n hσ g) (A w)) →
    ∀ (r β : ℂ), X.TerminalComparison U.representation S r →
      Z.TerminalComparison W.representation A β →
      ∃ e : Extension U.representation V.representation W.representation,
        Nonempty (MixedOperators.Signed e (glTwist σ n hσ) r β S A) := by
  let := D.topology
  intro hp hX hZ hU hW S A hS hA r β ex ez
  have x := TerminalComparison.dualAt (s.inputs.supportLeft y.source) hn hX hU ex
  have z := TerminalComparison.dualAt (s.inputs.supportRight y.source) hn hZ hW ez
  let e := s.dualExtension hn hX hZ (scalarEnd_of_standardQuotient hn hY) hU x y z
  exact ⟨e,s.signedOn σ hσ hn hY hp hX hZ U V W hU hW e y.forward.model S A hS hA r β ex ez⟩

end Sequence
end Langlands.Endoscopy.TwistedAubert.GLComplex
