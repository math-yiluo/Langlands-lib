import Langlands.Stabilization.Singular.AdelicClassProduct

/-! # Detecting empty semisimple classes at a place -/

open CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Singular
open Elliptic

/-- An adelic conjugacy class exists exactly when there is a local match at
all places. Conjugacy over any common test algebra containing the completion
also suffices, with independently chosen algebras at different places. -/
def SemisimpleSolubilityStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (r : SemisimpleDatum F G),
    let P := Nonempty (AdelicClasses F G r.geometricClass)
    (P ↔ ∀ v : Place F, ∃ c, MatchesAt r v c) ∧
    (P ↔ ∀ v : Place F, ∃ (y : PlaceGroupPoints F G v) (A : Type) (_ : CommRing A)
      (_ : Algebra F A) (l : placeCompletion F v →ₐ[F] A) (j : AlgebraicClosure F →ₐ[F] A),
      Function.Injective l ∧ IsConj (Lie.affineMap G j r.geometricPoint) (Lie.affineMap G l y))

end Langlands.Stabilization.Singular
