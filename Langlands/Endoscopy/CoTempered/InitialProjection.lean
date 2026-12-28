import Langlands.Endoscopy.CoTempered.JacquetProjection

/-! # Selecting the composition factors of an ordered Jacquet module -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Aubert.General SmoothRep SmoothRep.IrreducibleGrothendieckProof VirtualRepresentation
open scoped Classical
universe g r w

namespace InitialProjection

/-- In every subrepresentation containing a selected factor, some selected
irreducible is a quotient. The residual labels of these factors may differ. -/
def Detects {M : Type g} [Group M] [TopologicalSpace M] (X : SmoothRep.{0,g,r} ℂ M)
    (P : IrreducibleIsoClass.{0,g,r} ℂ M → Prop) : Prop :=
  ∀ K : SmoothRep.{0,g,r} ℂ M, IsSubrepresentation K X →
    ∀ (A : SmoothRep.{0,g,r} ℂ M) (hA : A.IsIrreducible), IsSubquotient A K →
      P (irreducibleIsoClass A hA) →
      ∃ (C : SmoothRep.{0,g,r} ℂ M) (hC : C.IsIrreducible),
        P (irreducibleIsoClass C hC) ∧ IsQuotient C K

end InitialProjection

/-- A single quotient retains the full multiplicity of each selected factor.
In particular the filtered multiplicity calculation on an unprojected Jacquet
module gives the projection data for the ordered induction. -/
def InitialProjectionStatement : Prop :=
  (∀ {M : Type g} [Group M] [TopologicalSpace M] (X : FiniteLengthObject.{0,g,r} ℂ M)
    (P : IrreducibleIsoClass.{0,g,r} ℂ M → Prop), InitialProjection.Detects X.val P →
    ∃ Q : FiniteLengthObject.{0,g,r} ℂ M, IsQuotient Q.val X.val ∧
      compositionFactors Q = (compositionFactors X).filter P) ∧
  ∀ {G : LocalGroup.{g}} [NonarchimedeanGroup G.X] {W : Type w}
    (π : G.Irr.{g,max g r}) (word : W →₀ ℕ) (z : W)
    (D : SmoothRep.{0,g,max g r} ℂ G.X) {P M U : Subgroup G.X}
    (split : IsSemidirectDecomposition P M U) (closed : IsClosed (U : Set G.X)),
    IsUnimodularModulus U closed →
    let J := (jacquetFunctor split closed).obj (G.model π)
    ∀ (finite : J.HasFiniteLength) (keep : IrreducibleIsoClass.{0,g,max g r} ℂ M → Prop),
      InitialProjection.Detects J keep →
      ∀ read : (W →₀ ℕ) →ₗ[ℕ] IrreducibleLattice.{0,g,max g r} ℂ M,
        (compositionFactors ⟨J,finite⟩).filter keep = read word →
        ∀ (τ : SmoothRep.{0,g,max g r} ℂ M) (ht : τ.IsIrreducible),
          read (Finsupp.single z 1) = generator (irreducibleIsoClass τ ht) →
          ((normalizedInductionFunctor split closed).obj τ).representation.Equiv D.representation →
          Nonempty (JacquetProjection.Data π word z D)

end Langlands.Endoscopy.CoTempered
