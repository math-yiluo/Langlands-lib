import Langlands.GroupScheme.Loop.GenericComparison
import Langlands.AlgebraicGeometry.IndSchemeTopology

/-! # The neutral fibre of a change of model -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

/-- For a generic isomorphism to a model with connected closed fibre, the
geometric fibre over the trivial framed torsor is preirreducible. -/
def PositiveImageStatement : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K]
    (J N : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K)))))
    [Smooth J.X.hom] [Smooth N.X.hom] [IsAffineHom J.X.hom] [IsAffineHom N.X.hom]
    (i : J ⟶ N) (p : grassmannian J ⟶ grassmannian N) (P : IndSchemePresentation (grassmannian J)),
    IsIso ((baseChange (Spec.algebraMap (PowerSeries K) (LaurentSeries K))).map i) →
    IsLoopMap i p →
    letI : Algebra (PowerSeries K) K := PowerSeries.constantCoeff.toAlgebra
    ConnectedSpace ((baseChange (Spec.algebraMap (PowerSeries K) K)).obj N).X.left →
    let A := CommAlgCat.of (CommRingCat.of K) K
    letI : TopologicalSpace (Grassmannian J A) := P.geometricTopology
    IsPreirreducible {z : Grassmannian J A | p.app A z = Quotient.mk _ (ofLoop N (1 : (loop N).obj A))}

end Langlands.GroupScheme.Loop
