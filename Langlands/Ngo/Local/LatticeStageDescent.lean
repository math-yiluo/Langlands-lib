import Langlands.Ngo.Counting.LatticeOrbit
import Langlands.AlgebraicGeometry.IndSchemePresentation.ProjectiveReduction

/-! # A projective family of orbit representatives over the ground field -/

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme

namespace Langlands.Ngo.Local

/-- If the orbit relation after extending scalars is the kernel pair of an
étale cover of a separated quasi-compact scheme, a reduced projective closed
subscheme over the ground field has a finite surjective action map. -/
def LatticeStageDescentStatement : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K]
    {F : CommAlgCat.{u} k ⥤ Type v}
    (M : IndSchemePresentation (k := CommRingCat.of k) F), M.Projective →
    ∀ (R : M.Reduction) (D : GroupScheme (Spec (CommRingCat.of k)))
      (b : SchemeAction D R.X)
      (Y : Over (Spec (CommRingCat.of K))) [QuasiCompact Y.hom] [IsSeparated Y.hom],
      let P := Over.pullback (Spec.algebraMap k K)
      ∀ π : P.obj R.X ⟶ Y, Etale π.left → Surjective π.left →
        IsPullback (P.map b.hom) (P.map (snd D.X R.X)) π π →
        ∃ (Z : Over (Spec (CommRingCat.of k))) (j : Z ⟶ R.X),
          IsReduced Z.left ∧ IsProjectiveMorphism Z.hom ∧ IsClosedImmersion j.left ∧
          IsFinite ((D.X ◁ j) ≫ b.hom).left ∧ Surjective ((D.X ◁ j) ≫ b.hom).left

end Langlands.Ngo.Local
