import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.FourierZeroExtensionInputs
import WeilConjectures.SixFunctors.ProEtale.Adic.CondensedModelUpperStarComp
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.OpenImmersionEssImage
import WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# The restriction of an extension by zero

This module proves `Langlands.Henniart.Laumon.ZeroExtensionPullbackStatement`: for a lisse sheaf
`F` on an open `U` of `X`, with `j : U → X` the inclusion, and a morphism `h : T → U`, the
pullback along `h ≫ j` of the cohomology sheaf `𝓗ⁿ(j_!F)` vanishes for `n ≠ 0` and is `h^*F`
for `n = 0`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

section Restriction

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- For an open immersion `ι : U → X`, a morphism `h : T → U` and a module object `N` over the
condensed coefficient ring on `U`: `(h ≫ ι)^* E_X⁻¹(ι_! N) ≅ h^* E_U⁻¹(N)`, where `E` is the
equivalence `adicSheafEquivCondensedMod` between `ℓ`-adic sheaves and module objects. It
composes `(h ≫ ι)^* ≅ ι^* ⋙ h^*` (`adicUpperStarComp`), the commutation of `E⁻¹` with pullbacks
(`upperStarCondensedModInverseIso`) and the isomorphism `N ≅ ι^* ι_! N`, the unit of
`ι_! ⊣ ι^*`, an isomorphism because `ι_!` is fully faithful. -/
def adicUpperStarInverseLowerShriekIso {X U T : Scheme.{u}} (ι : U ⟶ X) [IsOpenImmersion ι]
    (h : T ⟶ U)
    (N : Mod (Sheaf (Scheme.ProEt.topology U) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) U)) :
    (h ≫ ι)^*ᵃ[ℓ].obj ((adicSheafEquivCondensedMod ℓ X).inverse.obj
        ((ι)_!open⟦Profinite.padicAlgClRingObj ℓ⟧.obj N)) ≅
      (h)^*ᵃ[ℓ].obj ((adicSheafEquivCondensedMod ℓ U).inverse.obj N) :=
  (adicUpperStarComp ℓ h ι).app _ ≪≫
    (h)^*ᵃ[ℓ].mapIso ((upperStarCondensedModInverseIso ℓ ι).symm.app _ ≪≫
      (adicSheafEquivCondensedMod ℓ U).inverse.mapIso
        (asIso ((openImmersionLowerShriekUpperStarAdjunction
          (Profinite.padicAlgClRingObj ℓ) ι).unit.app N)).symm)

end Restriction

/-- **The restriction of an extension by zero** (`ZeroExtensionPullbackStatement`). -/
theorem zeroExtensionPullback : ZeroExtensionPullbackStatement.{u} := by
  intro k _ _ ℓ _ _ X _ _ _ U F T h
  let M := (adicSheafEquivCondensedMod ℓ U).functor.obj F.obj
  have key : ∀ n : ℤ, Nonempty ((h ≫ U.ι)^*ᵃ[ℓ].obj
      (curveCohomologySheaf ℓ X.left (zeroExtendedLisse k ℓ X U F) n) ≅
        (h)^*ᵃ[ℓ].obj ((adicSheafEquivCondensedMod ℓ U).inverse.obj
          ((DerivedCategory.homologyFunctor _ n).obj
            ((DerivedCategory.singleFunctor _ 0).obj M)))) := fun n =>
    ⟨(h ≫ U.ι)^*ᵃ[ℓ].mapIso ((adicSheafEquivCondensedMod ℓ X.left).inverse.mapIso
        ((Functor.mapDerivedCategoryHomologyFunctorIso
          ((U.ι)_!open⟦Profinite.padicAlgClRingObj ℓ⟧) n).symm.app
          ((DerivedCategory.singleFunctor _ 0).obj M))) ≪≫
      adicUpperStarInverseLowerShriekIso ℓ U.ι h _⟩
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨e⟩ := key n
    refine IsZero.of_iso ?_ e
    refine Functor.map_isZero _ (Functor.map_isZero _ ?_)
    rcases lt_or_gt_of_ne hn with h' | h'
    · exact DerivedCategory.isZero_of_isGE _ 0 n h'
    · exact DerivedCategory.isZero_of_isLE _ 0 n h'
  · obtain ⟨e⟩ := key 0
    exact ⟨e ≪≫ (h)^*ᵃ[ℓ].mapIso ((adicSheafEquivCondensedMod ℓ U).inverse.mapIso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app M) ≪≫
      (adicSheafEquivCondensedMod ℓ U).unitIso.symm.app F.obj)⟩

end Langlands.Henniart.Laumon
