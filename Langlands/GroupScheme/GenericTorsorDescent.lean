import Langlands.GroupScheme.InvariantPullback
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# Invariant morphisms from covers generically given by torsors

The descent step in Ngô, Lemma 5.2.2, with arbitrary parameter schemes.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace Langlands.GroupScheme.SchemeAction

/-- The action is transitive with unique transporter above `U`, and the
projection is surjective there. For finite flat covers of finite presentation
these conditions give a torsor on `U`. -/
def IsTorsorOn {X : Scheme.{u}} {W : GroupScheme X} {P : Over X}
    (σ : SchemeAction W P) (U : X.Opens) : Prop :=
  (U : Set X) ⊆ Set.range P.hom ∧
  ∀ (R : Over X), Set.range R.hom ⊆ (U : Set X) →
    ∀ z z' : R ⟶ P, ∃! w : R ⟶ W.X, σ.act w z = z'

/-- On a smooth family, an invariant map from a finite flat cover to a
separated scheme descends if there is a torsor over a fibrewise dense open. -/
def GenericTorsorDescentStatement : Prop :=
  ∀ (X S : Scheme.{u}) (x : X ⟶ S) [Smooth x]
    (W : GroupScheme X) (P : Over X) [IsFinite P.hom] [Flat P.hom]
    (σ : SchemeAction W P) (U : X.Opens), σ.IsTorsorOn U →
    (∀ s : S, Dense (x.fiberι s ⁻¹' (U : Set X))) →
    Surjective P.hom ∧ ∀ (C : Over X) [IsSeparated C.hom] (γ : P ⟶ C),
      σ.IsInvariant γ → ∃! a : X ⟶ C.left, a ≫ C.hom = 𝟙 X ∧ P.hom ≫ a = γ.left

end Langlands.GroupScheme.SchemeAction
