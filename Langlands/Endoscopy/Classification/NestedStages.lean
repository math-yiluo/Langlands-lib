import Langlands.Endoscopy.Classification.RefinedResolution
import Langlands.Endoscopy.Classification.OccurrenceSplitting
import Langlands.Endoscopy.Classification.LeviSignedAction

/-! # Residual generators for nested presentations -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators
open Packet Packet.BlockProjection Langlands.Induction.BinaryTensor
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,r,o,a}} {R : D.Operators}
    {q p : B.Presentation x} {n : B.Presentation q.residual}

namespace NestedStages

abbrev base (h : p.residual = n.residual) :
    (B.packet p.residual).Occ ≃ (B.packet n.residual).Occ :=
  Equiv.cast (congrArg (fun y => (B.packet y).Occ) h)

abbrev outer (q : B.Presentation x) (k : (B.packet q.residual).Occ) :=
  ((B.group q.residual).model ((B.packet q.residual).label k)).representation

abbrev inner (R : D.Operators) (h : p.residual = n.residual)
    (j : (B.packet p.residual).Occ) :=
  R.ind n ((B.packet n.residual).toSupport (base h j))

abbrev combined (R : D.Operators) (p : B.Presentation x) (j : (B.packet p.residual).Occ) :=
  R.ind p ((B.packet p.residual).toSupport j)

/-- An identification of the two induced models for each occurrence at the base. -/
abbrev Equivalences (R : D.Operators) (h : p.residual = n.residual) :=
  ∀ j, ((R.model q).ind (external (R.linear.product q) (inner R h j))).Equiv (combined R p j)

variable {h₀ : p.residual = n.residual} (A : Equivalences R h₀) (d : R.OccurrenceSplitting n)

abbrev index (h : p.residual = n.residual) : (Σ j, d.slot (base h j)) ≃ (B.packet q.residual).Occ :=
  (Equiv.sigmaCongrLeft (β := d.slot) (base h)).trans d.index

def resolution : R.OccurrenceResolution q p :=
  stageResolution (π := combined R p) (index d h₀) (R.model q) (R.linear.product q)
    (outer q) (inner R h₀) (fun j => d.split (base h₀ j)) A

abbrev lift (q p : B.Presentation x) {n : B.Presentation q.residual} (z : n.Word) :=
  p.signedLift (pad q.keep (n.component z))

abbrev residualOp (R : D.Operators) (h : p.residual = n.residual)
    (z : n.Word) (j : (B.packet p.residual).Occ) :=
  R.selfMap n z ((B.packet n.residual).toSupport (base h j))

/-- The inner self-intertwiner on sections corresponds to the padded operator
in the refined presentation. -/
def InnerOperators : Prop :=
  ∀ (z : n.Word) j f,
    A j (Summands.onSections (R.model q)
      (Summands.tensorRight (R.linear.product q) (residualOp R h₀ z j)) f) =
    R.pairedOp p ((B.packet p.residual).toSupport j) (lift q p z) (A j f)

theorem scalar (h : InnerOperators A) (z : n.Word) :
    ∀ k j f, (resolution A d).forward k j (B.sign q.residual k (n.component z) • f) =
      R.pairedOp p ((B.packet p.residual).toSupport j) (lift q p z)
        ((resolution A d).forward k j f) :=
  stageResolution_scalar (π := combined R p) (index d h₀) (R.model q) (R.linear.product q)
    (outer q) (inner R h₀) (fun j => d.split (base h₀ j)) A
    (fun k => B.sign q.residual k (n.component z)) (residualOp R h₀ z)
    (fun j => R.pairedOp p ((B.packet p.residual).toSupport j) (lift q p z))
    (fun j => d.eigen z (base h₀ j)) (h z)

theorem residual (h : InnerOperators A) (laws : R.ActionLaws q)
    (b : Multiplicative (B.P q.residual).family.Full) :
    ∃ m, p.componentHom m = q.componentHom (q.residualGen b) ∧
      (resolution A d).Carries (q.residualGen b) m := by
  obtain ⟨z,hz⟩ := n.word_lifts b.toAdd
  have eq : Multiplicative.ofAdd ((B.P q.residual).family.centralRelations.mkQ (n.component z)) =
      b := congrArg Multiplicative.ofAdd hz
  refine ⟨lift q p z,?_,?_⟩
  · rw [lift,p.componentHom_signedLift,q.componentHom_residual,← hz,
      q.blockInclusion.inclusion_mkQ]
  intro k j f
  have e := laws.residual k (n.component z) f
  rw [eq] at e
  exact (congrArg ((resolution A d).forward k j) e).trans (scalar A d h z k j f)

/-- Only generators on the outer GL factors are left. -/
def OuterOperators : Prop :=
  ∀ u ∈ Set.range q.permGen ∪ Set.range q.reflGen, ∃ m,
    p.componentHom m = q.componentHom u ∧ (resolution A d).Carries u m

theorem generators (h : InnerOperators A) (laws : R.ActionLaws q) (ho : OuterOperators A d) :
    (resolution A d).OnGenerators := by
  rintro _ ((⟨b,rfl⟩ | hσ) | hj)
  · exact residual A d h laws b
  · exact ho _ (Or.inl hσ)
  · exact ho _ (Or.inr hj)

theorem compare (h : InnerOperators A) (laws : R.ActionLaws q) (desc : R.Descent p)
    (low : R.ALIR q.residual) (innerLaws : R.ActionLaws n)
    (outerOps : ∀ d, OuterOperators A d) :
    R.Descent q ∧ ∀ (z : q.Word) f,
      R.value q z f = R.markedValue p (q.component z + (B.P x).sArthur) f := by
  obtain ⟨D⟩ := low.occurrenceSplitting innerLaws
  have gen := generators A D h laws (outerOps D)
  exact ⟨(resolution A D).descent gen laws desc,(resolution A D).marked gen laws desc⟩

end NestedStages
end Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators
