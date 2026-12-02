import Langlands.MathlibBase
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.OpenClosedConservative
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UpperLowerStar
import WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# The derived pullback of an extension by zero along a map missing the open

For an open immersion `j : U → X` and a morphism `g : W → X` whose image misses the image of
`j`, the derived pullback `Lg^*` kills the levelwise extension by zero `D(j_!) M` of every
complex `M` of module objects on `U`, and all its shifts. The module statement for a single
module object is weil-conjectures'
`ProEtale.CondensedRing.isZero_upperStar_obj_openImmersionLowerShriek_of_disjoint`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.ProEtale

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- The derived pullback `Lg^*` kills a complex as soon as the underived pullback `g^*` kills all
its cohomology objects: `Lg^*` is the levelwise functor `D(g^*)`, and `g^*` is exact. -/
theorem isZero_leftDerivedUpperStar_obj_of_isZero_homology {W X : Scheme.{u}} (g : W ⟶ X)
    (N : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (hN : ∀ n : ℤ, IsZero ((g)^*⟦Λ⟧.obj ((DerivedCategory.homologyFunctor _ n).obj N))) :
    IsZero (L((g)^*⟦Λ⟧).obj N) :=
  (Functor.isZero_mapDerivedCategory_obj _ N hN).of_iso
    ((leftDerivedUpperStarIsoMapDerivedCategory Λ g).app N)

/-- **The derived pullback of an extension by zero along a morphism missing the open vanishes**:
for an open immersion `j : U → X`, a morphism `g : W → X` whose image is disjoint from that of
`j`, a complex `M` on `U` and an integer `a`, `Lg^* ((D(j_!) M)[a]) = 0`. The `n`-th cohomology
object of `(D(j_!) M)[a]` is `j_!` of the `(a + n)`-th cohomology object of `M`, which `g^*`
kills. -/
theorem isZero_leftDerivedUpperStar_obj_shift_openImmersionLowerShriek
    {U W X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] (g : W ⟶ X)
    (hjg : Disjoint (Set.range j.base) (Set.range g.base))
    (M : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology U) Ab.{u + 1})
      (condensedRingObj Λ U))) (a : ℤ) :
    IsZero (L((g)^*⟦Λ⟧).obj ((shiftFunctor _ a).obj ((D((j)_!open⟦Λ⟧)).obj M))) :=
  isZero_leftDerivedUpperStar_obj_of_isZero_homology Λ g _ fun n ↦
    (isZero_upperStar_obj_openImmersionLowerShriek_of_disjoint Λ j g hjg _).of_iso
      ((g)^*⟦Λ⟧.mapIso
        ((((DerivedCategory.homologyFunctor _ 0).shiftIso a n (a + n) rfl).app _) ≪≫
          (((j)_!open⟦Λ⟧).mapDerivedCategoryHomologyFunctorIso (a + n)).symm.app M))

end Langlands.ProEtale
