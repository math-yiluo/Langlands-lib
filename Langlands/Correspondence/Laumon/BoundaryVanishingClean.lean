import Langlands.MathlibBase
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.OpenClosedTriangle
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.OpenImmersionLowerStarFullyFaithful
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Compactification.CompactificationRefinementLocalizing

/-!
# Cleanliness from vanishing at the boundary

Let `j : U ⟶ X` be a quasi-compact open immersion and `i : Z ⟶ X` a closed immersion onto its
complement. For a complex `K` on `U`, if the derived restriction `Li^* (Rj_* K)` to `Z` is zero,
then `Rj_* K ≅ j_! K` (`nonempty_rightDerivedLowerStar_iso_lowerShriek_of_isZero`). Here
`j_! K` is the derived lower shriek `rightDerivedLowerShriekOfCompactification` attached to the
trivial compactification `U ⟶[j] X ⟶[𝟙] X` of `j`.

Write `M = Rj_* K`. In the open–closed triangle `Dj_! Lj^* M ⟶ M ⟶ Ri_* Li^* M ⟶`
(`AlgebraicGeometry.ProEtale.CondensedRing.exists_distTriang_openClosed_derived`) the third
object is zero, so the first map is an isomorphism. The counit `Lj^* Rj_* K ⟶ K` is an
isomorphism because `Rj_*` is fully faithful
(`isIso_derivedUpperStarLowerStarAdjunction_counit_of_isOpenImmersion`). So
`M ≅ Dj_! Lj^* M ≅ Dj_! K`, and `R(𝟙_X)_* ≅ 𝟭` (`refinementDerivedLowerStarId`) identifies
`Dj_! K` with the lower shriek of the trivial compactification.
-/

noncomputable section

universe u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {X U Z : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j] (i : Z ⟶ X)
  [IsClosedImmersion i]

include i in
/-- **Cleanliness from vanishing at the boundary.** If `Li^* (Rj_* K)` vanishes on the closed
complement `Z` of the quasi-compact open `U`, then `Rj_* K` is isomorphic to the extension by
zero `j_! K`. -/
theorem nonempty_rightDerivedLowerStar_iso_lowerShriek_of_isZero
    (hij : IsCompl (Set.range i.base) (Set.range j.base))
    (K : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology U) Ab.{u + 1})
      (condensedRingObj Λ U)))
    (h : IsZero ((CondensedRing.upperStar Λ i).leftDerivedFunctor.obj
      ((CondensedRing.lowerStar Λ j).rightDerivedFunctor.obj K))) :
    Nonempty ((CondensedRing.lowerStar Λ j).rightDerivedFunctor.obj K ≅
      (rightDerivedLowerShriekOfCompactification Λ (Compactification.ofIsOpenImmersion j)).obj
        K) := by
  set M := (CondensedRing.lowerStar Λ j).rightDerivedFunctor.obj K
  obtain ⟨δ, hT⟩ := exists_distTriang_openClosed_derived Λ j i hij M
  have h₃ : IsZero ((CondensedRing.lowerStar Λ i).rightDerivedFunctor.obj
      ((CondensedRing.upperStar Λ i).leftDerivedFunctor.obj M)) :=
    Functor.map_isZero _ h
  have hiso : IsIso
      ((derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction' Λ j).counit.app M) :=
    (Triangle.isZero₃_iff_isIso₁ _ hT).1 h₃
  exact ⟨(asIso ((derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction' Λ j).counit.app
      M)).symm ≪≫
    (D((j)_!open⟦Λ⟧)).mapIso (asIso ((derivedUpperStarLowerStarAdjunction Λ j).counit.app K)) ≪≫
    ((refinementDerivedLowerStarId Λ X).app _).symm⟩

end Langlands.Henniart.Laumon
