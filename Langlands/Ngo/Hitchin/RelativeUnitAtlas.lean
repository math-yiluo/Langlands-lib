import Langlands.Ngo.Hitchin.UnitPowerBunAtlas
import Langlands.Ngo.Hitchin.BunAlongLifting

/-! # A common relative chart for unit powers and their extensions -/

universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.GroupScheme
open Langlands.AlgebraicGeometry.Stacks

namespace Langlands.Ngo.Hitchin

set_option autoImplicit false

/-- On a constant smooth proper curve over an affine locally Noetherian base,
a smooth homomorphism from a finite power of a unit restriction admitting
reductions of every geometric bundle gives a common presentation of both stacks. -/
def RelativeUnitAtlasStatement : Prop :=
  ∀ {k : Type u} [Field k] (X₀ : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X₀.hom] [IsProper X₀.hom]
    {B : Scheme.{u}} [IsAffine B] [IsLocallyNoetherian B] (X : Over B)
    {w : X.left ⟶ X₀.left} {l : B ⟶ Spec (.of k)}, IsPullback w X.hom X₀.hom l →
    ∀ {V : Scheme.{u}} (p : V ⟶ X.left) [IsFinite p] [Flat p] [LocallyOfFinitePresentation p]
      {J K : CommGroupScheme X.left} [IsAffineHom J.X.hom] [Smooth J.X.hom]
      {I : Type v} [Fintype I], UnitRestriction p J → PowerCoordinates J K I →
    ∀ {H : CommGroupScheme X.left} [IsAffineHom H.X.hom] [Smooth H.X.hom] (i : K ⟶ H),
      Smooth (CommGroupScheme.groupHom i).hom.hom.left →
      (∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (c : Spec (.of Ω) ⟶ B)
        (R : Bun X H.toGrp (Over.mk c)), ∃ A : Bun X K.toGrp (Over.mk c),
          Nonempty (BunAlong.maps X (CommGroupScheme.groupHom i) A R)) →
      ∃ (U : Over B) (P : Bun X K.toGrp U) (Q : Bun X H.toGrp U),
        LocallyOfFinitePresentation U.hom ∧
        Nonempty (BunAlong.maps X (CommGroupScheme.groupHom i) P Q) ∧
        IsSmoothSurjectivePresentation (bunStack X K.toGrp) (BunAlong.obj X K.toGrp P) ∧
        IsSmoothSurjectivePresentation (bunStack X H.toGrp) (BunAlong.obj X H.toGrp Q)

end Langlands.Ngo.Hitchin
