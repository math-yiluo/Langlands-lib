import Langlands.GroupScheme.GaloisPointRational
import Langlands.GroupScheme.SubgroupFunctor

/-! # Rational conjugation along a normal subgroup -/

noncomputable section
open CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric

/-- When the pointwise image is normal and the geometric conjugation
action has trivial stabilizer at a given element, every rational right
translate by the image is reached by a unique rational conjugator in
the source. The intended map includes a radical into a parabolic. -/
def RationalRadicalConjugationStatement : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] [IsAlgClosed K] [IsGalois k K]
    {U P : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom U.X.hom] [LocallyOfFiniteType U.X.hom] [IsAffineHom P.X.hom]
    (j : U ⟶ P), (SubgroupFunctor.range j).IsNormal →
    ∀ t : rationalPoints P,
      let i := rationalPoints.map ((GroupScheme.baseChange (baseMap k K)).map j)
      let a := rationalExtend k K P t
      (∀ v : rationalPoints (baseChanged k K U), Commute (i v) a → v = 1) →
      ∀ u : rationalPoints U, ∃! v : rationalPoints U,
        rationalPoints.map j v * t * (rationalPoints.map j v)⁻¹ = t * rationalPoints.map j u

end Langlands.Stabilization.Geometric
