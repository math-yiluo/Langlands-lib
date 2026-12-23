import Langlands.Endoscopy.MW.DualTwist
import Langlands.Endoscopy.MW.PointedSpace
import Langlands.Endoscopy.MW.CentralClass

/-! # Triplets with rational origin and their central Weil classes -/

noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Ngo LocalDuality SimultaneousTransfer SemidirectProduct Weil.Archimedean

attribute [local instance] geometricAffine

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (d : GaloisPinningData F (AlgebraicClosure F) G) {W : Type} [Group W] [TopologicalSpace W]
  (ρ : W →ₜ* (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))

/-- The action on the dual center, independent of the space automorphism. -/
def weilCentreAction : W →* MulAut (dualCentre (pinningDatum d)) :=
  (centreAction (pinningDatum d)).comp
    ((basedAutomorphisms (pinningDatum d).datum (pinningDatum d).base).subtype.comp
      ((pinningStar d).comp ρ.toMonoidHom))

/-- Continuous central Weil cocycles of the pinned group. -/
abbrev WeilCocycles := centralCocycles (pinningDatum d) (weilCentreAction d ρ)

/-- Continuous central Weil classes of the pinned group. -/
abbrev WeilClass := CentralH1 (pinningDatum d) (weilCentreAction d ρ)

/-- In coordinates at a rational point the whole space is the group with right
translation twisted by `θ`. The class `a` can be varied independently. -/
structure Triplet where
  reductive : IsConnectedReductive G
  θ : G ≅ G
  finite : ∃ n : ℕ, 0 < n ∧ pinnedTwist d θ ^ n = 1
  a : WeilClass d ρ

/-- The real Weil projection expressed in the chosen algebraic closure. -/
def realWeilProjection : RealWeil →ₜ* (AlgebraicClosure ℝ ≃ₐ[ℝ] AlgebraicClosure ℝ) := by
  letI : IsAlgClosure ℝ ℂ := ⟨inferInstance, Algebra.IsAlgebraic.of_finite ℝ ℂ⟩
  let e := (IsAlgClosure.equiv ℝ ℂ (AlgebraicClosure ℝ)).autCongr
  exact { e.toMonoidHom.comp RealWeil.toGalois.toMonoidHom with
    continuous_toFun := (continuous_of_discreteTopology (f := fun b : Bool =>
      e (if b then Complex.conjAe else 1))).comp RealWeil.continuous_parity }

/-- The three local specializations use the local Weil groups. -/
abbrev NonarchTriplet [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] := Triplet d (Weil.Local.SepClosed.localProjection F (AlgebraicClosure F))

/-- Real triplets with the Weil action through complex conjugation. -/
abbrev RealTriplet {H : GroupScheme (Spec (CommRingCat.of ℝ))}
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
    (p : GaloisPinningData ℝ (AlgebraicClosure ℝ) H) := Triplet p realWeilProjection

/-- Complex triplets with the trivial Galois action. -/
abbrev ComplexTriplet {H : GroupScheme (Spec (CommRingCat.of ℂ))}
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
    (p : GaloisPinningData ℂ (AlgebraicClosure ℂ) H) :=
  Triplet p (1 : ComplexWeil →ₜ* (AlgebraicClosure ℂ ≃ₐ[ℂ] AlgebraicClosure ℂ))

/-- Coordinates of a dual central point. -/
def centralPoint : dualCentre (pinningDatum d) →* DualPoints d :=
  (dualSection (pinningDatum d)).comp (dualCentre (pinningDatum d)).subtype

/-- Multiplication by a representative on each Weil fiber. -/
def shift (a : WeilCocycles d ρ) (x : LGroup d ρ.toMonoidHom) : LGroup d ρ.toMonoidHom :=
  inl (centralPoint d (a.val x.right)) * x

namespace Triplet
variable {d ρ} (T : Triplet d ρ)

/-- Twisted space of rational points with origin `1`. -/
def space := rationalTwist T.θ

/-- Cocycle representatives of the third entry. -/
def Represents (a : WeilCocycles d ρ) : Prop := centralClass _ _ a = T.a

/-- The obstruction in I.1.5 for a character on the group of rational points. -/
def Obstructed (ω : rationalPoints G →* ℂˣ) : Prop := ∃ z, FixedCentral T.θ z ∧ ω z ≠ 1

end Triplet

/-- Triplets in a rational chart, with independent changes of origin and of
central representative. The shift of the L-group is separate from its twist. -/
def TripletStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (_hG : IsConnectedReductive G)
    (d : GaloisPinningData F (AlgebraicClosure F) G) {W : Type} [Group W] [TopologicalSpace W]
    (ρ : W →ₜ* (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)),
    (∀ θ : G ≅ G, FiniteGeometricOuterOrder θ → ∀ a : WeilClass d ρ,
      ∃ T : Triplet d ρ, T.θ = θ ∧ T.a = a) ∧
    (∃ T : Triplet d ρ, T.θ = Iso.refl G ∧ T.a = 1 ∧ T.Represents 1 ∧
      ∀ p q, T.space.conj p q = p⁻¹ * q * p) ∧
    (∀ T : Triplet d ρ, FiniteGeometricOuterOrder T.θ ∧
      (∃ a, T.Represents a) ∧
      (∀ b : rationalPoints G, ∃ U : Triplet d ρ, U.θ = adjointAt T.θ b ∧ U.a = T.a ∧
        pinnedTwist d U.θ = pinnedTwist d T.θ ∧ dualSchemeTwist d U.θ = dualSchemeTwist d T.θ ∧
        (∀ ω, U.Obstructed ω ↔ T.Obstructed ω)) ∧
      ∀ ω : rationalPoints G →* ℂˣ, T.Obstructed ω → ∀ f : rationalPoints G → ℂ,
        (∀ g x, f (T.space.conj g x) = (ω g : ℂ) * f x) → f = 0) ∧
    (∀ a : WeilCocycles d ρ, ∃ A : MulAut (LGroup d ρ.toMonoidHom),
      (∀ x, A x = shift d ρ a x) ∧ (∀ g, A (inl g) = inl g)) ∧
    ∀ a b : WeilCocycles d ρ, centralClass _ _ a = centralClass _ _ b ↔
      ∃ z : dualCentre (pinningDatum d), ∀ x,
        shift d ρ b x = inl (centralPoint d z) * shift d ρ a x * (inl (centralPoint d z))⁻¹

end Langlands.Endoscopy.MW
