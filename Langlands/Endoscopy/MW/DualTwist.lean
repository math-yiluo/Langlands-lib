import Langlands.Endoscopy.MW.PinnedTwist
import Langlands.Endoscopy.LocalDuality.PinnedCentre
import Mathlib.GroupTheory.SemidirectProduct

/-! # The twisted complex dual and the twisted L-space -/

noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Ngo LocalDuality SimultaneousTransfer Multiplicative SemidirectProduct

attribute [local instance] geometricAffine

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] (d : GaloisPinningData F (AlgebraicClosure F) G)

/-- The dual group in the pinning coordinates of `d`. -/
abbrev DualGroup := complexDual (pinningDatum d)

/-- The complex points of the dual group. -/
abbrev DualPoints := 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ (DualGroup d).X

/-- Dualizing the twist uses the inverse of the forward based action. -/
def dualSchemeTwist (θ : G ≅ G) : Aut (DualGroup d) :=
  dualPinnedAction (pinningDatum d) (pinnedTwist d θ)⁻¹

/-- The corresponding twist of complex points. -/
def dualPointTwist (θ : G ≅ G) : MulAut (DualPoints d) :=
  onSections (DualGroup d) (dualSchemeTwist d θ)

/-- The space of complex points of the twisted dual in left coordinates. -/
def twistedDual (θ : G ≅ G) := TwistedSpace.ofAut (dualPointTwist d θ)

variable [LocallyOfFiniteType G.X.hom] {W : Type} [Group W]
  (ρ : W →* (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))

/-- The action via the star action and pinned lifts on the dual. -/
def dualWeilAction : W →* MulAut (DualPoints d) :=
  (dualPointAction (pinningDatum d)).comp ((pinningStar d).comp ρ)

/-- The L-group for a homomorphism to the absolute Galois group. -/
abbrev LGroup := SemidirectProduct (DualPoints d) W (dualWeilAction d ρ)

/-- The Weil splitting obtained by conjugating the pinning by `y`. -/
def weilSectionAt (y : DualPoints d) : W →* LGroup d ρ :=
  (MulAut.conj (inl y : LGroup d ρ)).toMonoidHom.comp inr

/-- The twist with the transported pinning, expressed in the original L-space. -/
def twistAt (A : MulAut (LGroup d ρ)) (y : DualPoints d) : LGroup d ρ :=
  inl y * (A (inl y))⁻¹

/-- The extension of the twist fixes the Weil section and acts by the dual twist
on the dual group. -/
def ExtendsTwist (θ : G ≅ G) (A : MulAut (LGroup d ρ)) : Prop :=
  (∀ g, A (inl g) = inl (dualPointTwist d θ g)) ∧ (∀ w, A (inr w) = inr w)

/-- The twisted dual and its unique extension to the L-group, including
transport to conjugate pinnings. -/
def DualTwistStatement : Prop :=
  ∀ {F : Type} [Field F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (d : GaloisPinningData F (AlgebraicClosure F) G) (θ : G ≅ G)
    {W : Type} [Group W] (ρ : W →* (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)),
    IsConnectedReductive (DualGroup d) ∧
    (∀ φ : G ≅ G, dualSchemeTwist d (θ ≪≫ φ) = dualSchemeTwist d θ * dualSchemeTwist d φ) ∧
    dualSchemeTwist d (Iso.refl G) = 1 ∧
    (∀ b, dualSchemeTwist d (adjointAt θ b) = dualSchemeTwist d θ) ∧
    (FiniteGeometricOuterOrder θ → ∃ n : ℕ, 0 < n ∧ dualSchemeTwist d θ ^ n = 1) ∧
    (∀ κ : DualTorus (pinningDatum d),
      ∃ κ' : DualTorus (pinningDatum d),
        dualPointTwist d θ (dualSection (pinningDatum d) κ) = dualSection (pinningDatum d) κ' ∧
        ∀ ν, κ' (ofAdd ν) = κ (ofAdd ((pinnedTwist d θ).val.coweightEquiv.symm ν))) ∧
    (∀ w, Commute (dualPointTwist d θ) (dualWeilAction d ρ w)) ∧
    (∃! A : MulAut (LGroup d ρ), ExtendsTwist d ρ θ A) ∧
    ∀ A : MulAut (LGroup d ρ), ExtendsTwist d ρ θ A →
      (∀ x, A x = ⟨dualPointTwist d θ x.left, x.right⟩) ∧
      (∀ g h, (TwistedSpace.ofAut A).right (inl g) (inl h) = inl ((twistedDual d θ).right g h)) ∧
      ∀ y : DualPoints d,
        (∀ x : LGroup d ρ, x = inl (x.left * dualWeilAction d ρ x.right y * y⁻¹) *
          weilSectionAt d ρ y x.right) ∧
        (∀ w, (TwistedSpace.ofAut A).ad (twistAt d ρ A y) (weilSectionAt d ρ y w) =
          weilSectionAt d ρ y w) ∧
        ∀ g, (TwistedSpace.ofAut A).ad (twistAt d ρ A y) (inl g) =
          inl (y * dualPointTwist d θ (y⁻¹ * g * y) * y⁻¹)

end Langlands.Endoscopy.MW
