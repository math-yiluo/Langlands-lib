import Langlands.GroupScheme.GaloisPointRational
import Langlands.GroupScheme.IdentityComponentRationalQuotient

/-! # Detecting rational components through integral affine families -/

universe u
open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

open IdentityComponent GaloisPointComparison

/-- A rational point is neutral precisely when all group homomorphisms
constant in integral affine families kill it. One can test in any isomorphic
presentation of the affine point functor. -/
def RationalFamiliesStatement : Prop :=
  ∀ {K : Type u} [Field K] (G : GroupScheme (Spec (CommRingCat.of K)))
    [Smooth G.X.hom] [IsAffineHom G.X.hom]
    (F : CommAlgCat.{u} (CommRingCat.of K) ⥤ GrpCat.{u}) (e : G.affinePointFunctor ≅ F),
    let k := CommAlgCat.of (CommRingCat.of K) K
    ∀ x : rationalPoints G, rationalComponentProjection G x = 1 ↔
      ∀ {Λ : Type u} [Group Λ] (φ : F.obj k →* Λ),
        (∀ (A : CommAlgCat.{u} (CommRingCat.of K)) [IsDomain A]
          (f g : A ⟶ k) (y : F.obj A), φ (F.map f y) = φ (F.map g y)) →
        φ (e.hom.app k (rationalCoeffEquiv K G x)) = 1

end Langlands.GroupScheme
