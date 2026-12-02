import Langlands.AlgebraicGeometry.AlgebraicSpace.SpaceBaseChange
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # The open fibrewise identity component of a smooth group presheaf -/

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace Langlands.AlgebraicGeometry.AlgebraicSpace

/-- Over a noetherian local spectrum, a group presheaf with a smooth étale surjective
atlas and smooth scheme representatives for all field restrictions has an open fibrewise
identity subgroup with a smooth affine étale surjective atlas.

The fibre criterion uses the connected component through the rational unit in every
smooth scheme representative of the restricted presheaf. -/
def SmoothGroupFibreIdentityStatement : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (G : (Over (Spec (.of R)))ᵒᵖ ⥤ GrpCat.{u + 1}),
    let F := G ⋙ forget GrpCat
    (∃ (U : Over (Spec (.of R))) (a : (schemeYoneda _).obj U ⟶ F),
      IsEtale a ∧ IsSurjective a ∧ Smooth U.hom) →
    (∀ (K : Type u) [Field K] (t : Spec (.of K) ⟶ Spec (.of R)),
      ∃ Q : Over (Spec (.of K)), Smooth Q.hom ∧
        Nonempty (((restrictPresheaf t).obj F).RepresentableBy Q)) →
    ∃ A : Subfunctor F,
      IsOpenImmersion A.ι ∧
      (∀ T : (Over (Spec (.of R)))ᵒᵖ,
        ∃ J : Subgroup (G.obj T), A.obj T = (J : Set (G.obj T))) ∧
      (∃ (U : Over (Spec (.of R))) (a : (schemeYoneda _).obj U ⟶ A.toFunctor),
        IsEtale a ∧ IsSurjective a ∧ Smooth U.hom ∧ IsAffine U.left) ∧
      ∀ (K : Type u) [Field K] (t : Spec (.of K) ⟶ Spec (.of R))
        (Q : Over (Spec (.of K))) (r : ((restrictPresheaf t).obj F).RepresentableBy Q),
        Smooth Q.hom →
        ∀ (V : Over (Spec (.of K))) (v : V ⟶ Q),
          r.homEquiv v ∈ A.obj (op ((Over.map t).obj V)) ↔
            Set.range v.left ⊆ connectedComponent
              ((r.homEquiv.symm (1 : G.obj (op ((Over.map t).obj
                (Over.mk (𝟙 (Spec (.of K)))))))).left (IsLocalRing.closedPoint K))

end Langlands.AlgebraicGeometry.AlgebraicSpace
