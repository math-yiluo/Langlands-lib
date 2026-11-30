import Langlands.AlgebraicGeometry.AlgebraicSpace.RingPoints
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Etale.Basic

/-!
# The finite étale lift in the proof of Proposition 5.2

The lifting assertion in Conrad's proof of Proposition 5.2 (printed pp.13–14): points of a
quasi-separated algebraic space with values in complete local rings lift simultaneously to an
affine étale chart after finite étale extensions of one fixed degree, and the product of the
extensions is finite étale of that degree over the product of the rings.
-/

universe u

open CategoryTheory Opposite Module
open _root_.AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology (ringTest)

namespace Langlands.AlgebraicGeometry.AlgebraicSpace

/-- The finite étale lift in Conrad's proof of Proposition 5.2. Let `X` be a quasi-separated
algebraic space over `Spec C` and `a : h_U → X` an étale surjective chart from an affine scheme.
There is `d > 0` such that for every family of complete local `C`-algebras `O i` and points
`x i ∈ X(O i)` there are `O i`-algebras `B i`, each étale and free of rank `d`, such that
`∏ B i` is étale and free of rank `d` over `∏ O i`, and a point `u ∈ U(∏ B i)` whose image
`a(u) ∈ X(∏ B i)` restricts in every factor `X(B i)` to the image of `x i`. -/
def ProductPointsFiniteEtaleLiftStatement : Prop :=
  ∀ (C : Type u) [CommRing C] (X : AlgebraicSpace (Spec (CommRingCat.of C)))
    (U : Over (Spec (CommRingCat.of C))) (a : (schemeYoneda _).obj U ⟶ X.presheaf),
    IsQuasiSeparated X → IsEtale a → IsSurjective a → IsAffine U.left →
      ∃ d : ℕ, 0 < d ∧
        ∀ (ι : Type u) (O : ι → Type u) [∀ i, CommRing (O i)] [∀ i, IsLocalRing (O i)]
          [∀ i, IsAdicComplete (IsLocalRing.maximalIdeal (O i)) (O i)] [∀ i, Algebra C (O i)]
          (x : ∀ i, RingPoints C X (O i)),
          ∃ (B : ι → Type u) (_ : ∀ i, CommRing (B i)) (_ : ∀ i, Algebra (O i) (B i))
            (_ : ∀ i, Algebra C (B i)) (_ : ∀ i, IsScalarTower C (O i) (B i)),
            (∀ i, Algebra.Etale (O i) (B i)) ∧
            (∀ i, Nonempty (Basis (Fin d) (O i) (B i))) ∧
            Algebra.Etale (∀ i, O i) (∀ i, B i) ∧
            Nonempty (Basis (Fin d) (∀ i, O i) (∀ i, B i)) ∧
            ∃ u : ringTest C (∀ i, B i) ⟶ U, ∀ i,
              RingPoints.changeRing (Pi.evalAlgHom C B i)
                  (uliftYonedaEquiv.{u + 1} ((schemeYoneda _).map u ≫ a)) =
                RingPoints.changeRing (IsScalarTower.toAlgHom C (O i) (B i)) (x i)

end Langlands.AlgebraicGeometry.AlgebraicSpace
