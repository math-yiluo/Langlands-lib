import Langlands.Correspondence.Laumon.PuncturedKummerPowerCover
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.LowerShriek.CompactlySupported
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.ShriekCompositionPadicAlgCl
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.Finite

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

local notation "𝐐[" l "]" => Profinite.padicAlgClRingObj l

variable (k : Type u) [Field k]

local notation "Specₖ" => Spec (CommRingCat.of k)

section FiniteCover

variable (n : ℕ) [NeZero n]

local notation "U" => fourierPuncturedLine k
local notation "C" => puncturedKummerCoverOver k n
local notation "π" => puncturedKummerCoverProjection k n

instance : IsFinite (puncturedKummerCoverProjection k n).left := by
  have := Scheme.isFinite_kummerStructureMap (Y := (U).left) (n := n) (f := puncturedCoordinate k)
  change IsFinite (pullback.fst _ _)
  infer_instance

instance : LocallyOfFiniteType (C).hom :=
  @locallyOfFiniteType_comp (C).left (U).left Specₖ (π).left (U).hom inferInstance inferInstance

instance : QuasiCompact (C).hom :=
  inferInstanceAs (QuasiCompact ((π).left ≫ (U).hom))

instance : IsSeparated (C).hom :=
  inferInstanceAs (IsSeparated ((π).left ≫ (U).hom))

variable [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

section Pushforward

variable [Etale (puncturedKummerCoverProjection k n).left]

set_option maxHeartbeats 400000 in
private def derivedKummerPushforwardIso :
    ((boundedConstructibleLowerStar ℓ π).obj (𝟙_ _)).obj ≅
      (DerivedCategory.singleFunctor _ 0).obj (kummerPushforward k ℓ n) := by
  let G := CondensedRing.lowerStar 𝐐[ℓ] (π).left
  let M := Mod (Sheaf (Scheme.ProEt.topology (C).left) Ab.{u + 1})
    (condensedRingObj 𝐐[ℓ] (C).left)
  let := preservesFiniteColimits_lowerStar_of_isFinite 𝐐[ℓ] (π).left
  let e := DerivedCategory.singleFunctorObjUnitIso M
  exact (boundedConstructibleLowerStarCompatibility ℓ π).app _ ≪≫
    G.rightDerivedFunctor.mapIso e.symm ≪≫
    G.rightDerivedFunctorIsoMapDerivedCategory.app _ ≪≫
    (G.mapDerivedCategorySingleFunctor 0).app _

/-- The finite Kummer pushforward of the constant module, as a bounded
constructible complex in degree zero. -/
def boundedConstructibleKummerPushforward :
    (boundedConstructible (condensedRingObj 𝐐[ℓ] (U).left)).FullSubcategory :=
  ⟨(DerivedCategory.singleFunctor _ 0).obj (kummerPushforward k ℓ n),
    (boundedConstructible _).prop_of_iso (derivedKummerPushforwardIso k n ℓ)
      ((boundedConstructibleLowerStar ℓ π).obj (𝟙_ _)).property⟩

private def puncturedKummerCoverShriekUnitIso :
    (boundedConstructibleLowerShriek ℓ (puncturedKummerCoverIso k n).hom).obj (𝟙_ _) ≅
      𝟙_ (Dᵇc((U).left)⟦𝐐[ℓ]⟧) := by
  let e := puncturedKummerCoverIso k n
  let G := boundedConstructibleLowerShriek ℓ e.hom
  let T := boundedConstructibleUpperStar 𝐐[ℓ] ℓ e.inv
  have sq : IsPullback e.inv (𝟙 U) e.hom (𝟙 U) :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  have := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq
  exact ((boundedConstructibleUpperStarId 𝐐[ℓ] ℓ U).symm.app (G.obj (𝟙_ _))) ≪≫
    (asIso (boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq)).app (𝟙_ _) ≪≫
    (boundedConstructibleLowerShriekId ℓ U).app (T.obj (𝟙_ _)) ≪≫
    (Functor.Monoidal.εIso T).symm

/-- The compact cohomology of the finite Kummer pushforward is that of the
constant complex on the covering punctured line. -/
def puncturedKummerCompactPushforwardIso :
    (boundedConstructibleLowerShriek ℓ (puncturedLineStructure k)).obj (𝟙_ _) ≅
      (boundedConstructibleLowerShriek ℓ (puncturedLineStructure k)).obj
        (boundedConstructibleKummerPushforward k n ℓ) := by
  let e := puncturedKummerCoverIso k n
  let s := puncturedLineStructure k
  let F := boundedConstructibleLowerShriek ℓ s
  have h : e.hom ≫ s = π ≫ s := Over.OverMorphism.ext (e.hom.w.trans (π).w.symm)
  let e₁ : (boundedConstructibleLowerStar ℓ π).obj (𝟙_ _) ≅
      boundedConstructibleKummerPushforward k n ℓ :=
    (ObjectProperty.fullyFaithfulι _).preimageIso (derivedKummerPushforwardIso k n ℓ)
  exact F.mapIso (puncturedKummerCoverShriekUnitIso k n ℓ).symm ≪≫
    (boundedConstructibleLowerShriekComp_padicAlgCl ℓ e.hom s).symm.app _ ≪≫
    (eqToIso (congrArg (boundedConstructibleLowerShriek ℓ) h)).app _ ≪≫
    (boundedConstructibleLowerShriekComp_padicAlgCl ℓ π s).app _ ≪≫
    F.mapIso ((boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ π).app _ ≪≫ e₁)

end Pushforward

end FiniteCover

end Langlands.Henniart.Laumon
