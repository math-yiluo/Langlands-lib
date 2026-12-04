import Langlands.MathlibBase
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Localizing

/-! # Classical right derived images from pro-étale derived base change -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.ProEtale

section Homology

variable {A B A' B' : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
  [Category* A'] [Abelian A'] [Category* B'] [Abelian B']
  [_root_.HasDerivedCategory A] [_root_.HasDerivedCategory B]
  [_root_.HasDerivedCategory A'] [_root_.HasDerivedCategory B']
  [EnoughInjectives A] [EnoughInjectives A']
  [Abelian.HasKInjectiveResolutions A] [Abelian.HasKInjectiveResolutions A']

/-- The comparison of ordinary right derived images obtained by taking cohomology of a
comparison on a sheaf in degree zero. -/
private def rightDerivedIsoOfDerivedExchange
    (F : A ⥤ B) (F' : A' ⥤ B') [F.Additive] [F'.Additive]
    (G : B ⥤ B') [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (G' : A ⥤ A') [G'.Additive] [PreservesFiniteLimits G'] [PreservesFiniteColimits G']
    {Lg : _root_.DerivedCategory B ⥤ _root_.DerivedCategory B'}
    {Lg' : _root_.DerivedCategory A ⥤ _root_.DerivedCategory A'}
    (eg : Lg ≅ G.mapDerivedCategory) (eg' : Lg' ≅ G'.mapDerivedCategory)
    (β : F.rightDerivedFunctor ⋙ Lg ⟶ Lg' ⋙ F'.rightDerivedFunctor)
    (M : A) (n : ℕ)
    (h : IsIso (β.app ((_root_.DerivedCategory.singleFunctor A 0).obj M))) :
    G.obj ((F.rightDerived n).obj M) ≅ (F'.rightDerived n).obj (G'.obj M) := by
  let K := (_root_.DerivedCategory.singleFunctor A 0).obj M
  have : IsIso (β.app K) := h
  exact G.mapIso (F.homologyRightDerivedFunctorObjSingleFunctorIso M n).symm ≪≫
    (G.mapDerivedCategoryHomologyFunctorIso n).app _ ≪≫
    (_root_.DerivedCategory.homologyFunctor B' n).mapIso
      ((eg.app _).symm ≪≫ asIso (β.app K) ≪≫
        F'.rightDerivedFunctor.mapIso (eg'.app K ≪≫ (G'.mapDerivedCategorySingleFunctor 0).app M)) ≪≫
    F'.homologyRightDerivedFunctorObjSingleFunctorIso (G'.obj M) n

end Homology

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

private abbrev Modules (X : Scheme.{u}) :=
  Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)

/-- On a module object `M`, the pullback of each classical right derived image is
isomorphic to the classical right derived image of the pullback. -/
def RightDerivedLowerStarBaseChange {X Y X' Y' : Scheme.{u}}
    (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X) (M : Modules Λ X) : Prop :=
  ∀ n : ℕ, Nonempty ((g)^*⟦Λ⟧.obj ((((f)_*⟦Λ⟧).rightDerived n).obj M) ≅
    (((f')_*⟦Λ⟧).rightDerived n).obj ((g')^*⟦Λ⟧.obj M))

set_option maxHeartbeats 600000 in
/-- The pro-étale derived base change map at an object in degree zero gives a comparison of the
classical right derived functors in every degree. -/
theorem rightDerivedLowerStarBaseChange_nonempty_iso {X Y X' Y' : Scheme.{u}}
    {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}
    (sq : CommSq g' f' f g) (M : Modules Λ X)
    (h : IsIso ((CondensedRing.baseChangeMap Λ sq).app ((_root_.DerivedCategory.singleFunctor _ 0).obj M))) :
    RightDerivedLowerStarBaseChange Λ f g f' g' M :=
  fun n ↦ ⟨rightDerivedIsoOfDerivedExchange (f)_*⟦Λ⟧ (f')_*⟦Λ⟧ (g)^*⟦Λ⟧ (g')^*⟦Λ⟧
    (leftDerivedUpperStarIsoMapDerivedCategory Λ g) (leftDerivedUpperStarIsoMapDerivedCategory Λ g')
    (CondensedRing.baseChangeMap Λ sq) M n h⟩

end Langlands.ProEtale
