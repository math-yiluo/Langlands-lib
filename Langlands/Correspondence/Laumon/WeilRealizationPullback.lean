import Langlands.MathlibBase
import WeilConjectures.WeilSheaf.SmoothPurityNativeDescentPullback

/-!
# Naturality of the pullback comparison for finite-base native descent

For a morphism `f : X ⟶ Y` of separated `k₀`-schemes of finite type over a finite field `k₀`,
this module proves that finite-base native descent `WeilComplex.finiteBaseNativeDescent`
(pullback of bounded constructible `ℚ̄_ℓ`-complexes to the geometric fibre with its canonical
Frobenius structure) commutes with pullback along `f`, as a natural isomorphism of functors

`finiteBaseNativeDescent ⋙ upperStar f ≅ finiteBaseTracePullback f ⋙ finiteBaseNativeDescent`.

The comparison is assembled after the fully faithful embedding of Weil complexes into the
derived category of condensed Weil objects, from the descent comparison
`WeilComplex.finiteBaseNativeDescentComparison`, the compatibility
`CondensedRing.upperStarCompGeometricFiberWeilLowerStarIso` of pullback with the geometric fibre,
and the derived pullback comparisons `ProEtaleWeilSheaf.upperStarMapDerivedCategoryCompIso` and
`CondensedRing.leftDerivedUpperStarIsoMapDerivedCategory`, and is then pulled back along that
embedding.
-/

noncomputable section

universe u

open CategoryTheory
open scoped CategoryTheory.Obj

-- Use the instances with which the arithmetic Fourier transform was defined.
attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry AlgebraicGeometry.ProEtale AlgebraicGeometry.WeilComplex
open scoped ProEtale.CondensedRing

variable {k₀ : Type u} [Field k₀] [Finite k₀] {l : ℕ} [Fact l.Prime]
  [Fact (ringChar k₀ ≠ l)] {X Y : Scheme.{u}}
  [X.Over (Spec (CommRingCat.of k₀))] [Y.Over (Spec (CommRingCat.of k₀))]
  [IsSeparated (X ↘ Spec (CommRingCat.of k₀))]
  [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k₀))]
  [QuasiCompact (X ↘ Spec (CommRingCat.of k₀))]
  [IsSeparated (Y ↘ Spec (CommRingCat.of k₀))]
  [LocallyOfFiniteType (Y ↘ Spec (CommRingCat.of k₀))]
  [QuasiCompact (Y ↘ Spec (CommRingCat.of k₀))]
  (f : X ⟶ Y) [f.IsOver (Spec (CommRingCat.of k₀))]

local instance : Fact (ringChar k₀).Prime := ⟨CharP.prime_ringChar k₀⟩
local instance : LocallyOfFiniteType (Over.mk (X ↘ Spec (CommRingCat.of k₀))).hom :=
  inferInstanceAs (LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k₀)))
local instance : QuasiCompact (Over.mk (X ↘ Spec (CommRingCat.of k₀))).hom :=
  inferInstanceAs (QuasiCompact (X ↘ Spec (CommRingCat.of k₀)))
local instance : IsSeparated (Over.mk (X ↘ Spec (CommRingCat.of k₀))).hom :=
  inferInstanceAs (IsSeparated (X ↘ Spec (CommRingCat.of k₀)))
local instance : LocallyOfFiniteType (Over.mk (Y ↘ Spec (CommRingCat.of k₀))).hom :=
  inferInstanceAs (LocallyOfFiniteType (Y ↘ Spec (CommRingCat.of k₀)))
local instance : QuasiCompact (Over.mk (Y ↘ Spec (CommRingCat.of k₀))).hom :=
  inferInstanceAs (QuasiCompact (Y ↘ Spec (CommRingCat.of k₀)))
local instance : IsSeparated (Over.mk (Y ↘ Spec (CommRingCat.of k₀))).hom :=
  inferInstanceAs (IsSeparated (Y ↘ Spec (CommRingCat.of k₀)))

variable (k₀ l X) in
/-- The fully faithful embedding of Weil complexes into the derived category of condensed
Weil objects. -/
def weilComplexCondensedFullyFaithful :
    ((objectProperty k₀ l X).ι ⋙
      (ProEtaleWeilSheaf.derivedEquivCondensed k₀ l X).functor).FullyFaithful :=
  (objectProperty k₀ l X).fullyFaithfulι.comp
    (ProEtaleWeilSheaf.derivedEquivCondensed k₀ l X).fullyFaithfulFunctor

/-- The pullback comparison of native descent after the embedding into condensed Weil objects. -/
def finiteBaseNativeDescentUpperStarCondensedIso :
    (finiteBaseNativeDescent (k₀ := k₀) (l := l) (X := Y) ⋙ upperStar f) ⋙
        ((objectProperty k₀ l X).ι ⋙ (ProEtaleWeilSheaf.derivedEquivCondensed k₀ l X).functor) ≅
      (finiteBaseTracePullback (k₀ := k₀) f ⋙ finiteBaseNativeDescent (k₀ := k₀) (l := l)) ⋙
        ((objectProperty k₀ l X).ι ⋙ (ProEtaleWeilSheaf.derivedEquivCondensed k₀ l X).functor) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (finiteBaseNativeDescent (k₀ := k₀) (l := l) (X := Y))
      ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (ObjectProperty.liftFullSubcategoryCompιIso _ _ _ _) _ ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ (ProEtaleWeilSheaf.upperStarMapDerivedCategoryCompIso k₀ l f) ≪≫
        (Functor.associator _ _ _).symm) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (finiteBaseNativeDescentComparison (k₀ := k₀) (l := l) (X := Y)) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _
      ((Functor.mapDerivedCategoryCompIsoOfIso
        (CondensedRing.upperStarCompGeometricFiberWeilLowerStarIso
          (CondensedRing.upperStarWeilCompatible (Profinite.padicAlgClRingObj l)
            f (comp_over f _)))).symm ≪≫
        Functor.isoWhiskerRight
          (CondensedRing.leftDerivedUpperStarIsoMapDerivedCategory
            (Profinite.padicAlgClRingObj l) f).symm _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (ObjectProperty.liftCompιIso
        (boundedConstructible (condensedRingObj (Profinite.padicAlgClRingObj l) X)) _
        (fun K ↦ CondensedRing.boundedConstructible_leftDerivedUpperStar_obj_of_scheme _ f K.obj
          K.property)).symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (finiteBaseTracePullback (k₀ := k₀) f)
      (finiteBaseNativeDescentComparison (k₀ := k₀) (l := l) (X := X)).symm ≪≫
    (Functor.associator _ _ _).symm

/-- **Pullback of finite-base native descent, naturally.** Pullback of Weil complexes along a
morphism `f : X ⟶ Y` of separated `k₀`-schemes of finite type, after native descent, is
naturally isomorphic to native descent after the pullback of bounded constructible complexes. -/
def finiteBaseNativeDescentUpperStarNatIso :
    finiteBaseNativeDescent (k₀ := k₀) (l := l) (X := Y) ⋙ upperStar f ≅
      finiteBaseTracePullback (k₀ := k₀) f ⋙ finiteBaseNativeDescent (k₀ := k₀) (l := l) :=
  ((weilComplexCondensedFullyFaithful k₀ l X).whiskeringRight _).preimageIso
    (finiteBaseNativeDescentUpperStarCondensedIso f)

end Langlands.Henniart.Laumon
