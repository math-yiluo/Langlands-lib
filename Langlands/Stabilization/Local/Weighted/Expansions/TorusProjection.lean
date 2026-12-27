import Langlands.GroupScheme.Torus.WeilRestrictionNormOne
import Langlands.GroupScheme.Torus.SplitPointTopology

/-! # Recognizing a torus projection from its geometric coordinates -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open CategoryTheory AlgebraicGeometry GroupScheme
open scoped CategoryTheory.MonObj

universe u

/-- Criterion for the projection in III.2.2. The coordinate equivalence
is natural after extension of scalars and recovers the given morphism
on the first set of coordinates. -/
def TorusProjectionStatement : Prop :=
  ∀ (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω]
    (I J : Type u) [Finite I] [Finite J]
    (X : CommAlgCat.{u} (CommRingCat.of K) ⥤ GrpCat.{u})
    (B : CommAlgCat.{u} (CommRingCat.of K)) (e : (X ⋙ forget GrpCat).CorepresentableBy B)
    (q : X ⟶ splitTorus.unitsFunctor I (CommRingCat.of K))
    (c : ∀ (R : CommAlgCat.{u} (CommRingCat.of K)) [Algebra Ω R] [IsScalarTower K Ω R],
      X.obj R ≃* (I ⊕ J → Rˣ)),
    (∀ (R : CommAlgCat.{u} (CommRingCat.of K)) [Algebra Ω R] [IsScalarTower K Ω R]
      (x : X.obj R) (i : I), c R x (.inl i) = (q.app R x : I → Rˣ) i) →
    (∀ {R S : CommAlgCat.{u} (CommRingCat.of K)} [Algebra Ω R] [Algebra Ω S]
      [IsScalarTower K Ω R] [IsScalarTower K Ω S] (f : R ⟶ S),
      (∀ a, f.hom (algebraMap Ω R a) = algebraMap Ω S a) →
      ∀ (x : X.obj R) j, c S (X.map f x) j = Units.map f.hom.toMonoidHom (c R x j)) →
    let G := Corepresented.groupScheme X e
    let π := Corepresented.groupSchemeMap e (splitTorus.corepresentableBy I (CommRingCat.of K)) q
    let b := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
    IsTorus G ∧ IsTorus (GroupScheme.kernel π) ∧
    ∀ U : Over (Spec (CommRingCat.of Ω)), Function.Surjective
      (fun x : U ⟶ ((GroupScheme.baseChange b).obj G).X =>
        x ≫ ((GroupScheme.baseChange b).map π).hom.hom)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.TorusProjectionStatement
