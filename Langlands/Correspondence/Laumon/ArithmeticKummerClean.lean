import Langlands.Correspondence.Laumon.AffineKummerOriginFibre
import Langlands.Correspondence.Laumon.ArithmeticFourierOriginFibre
import Langlands.Correspondence.Laumon.ArithmeticKummerVanishing
import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.Additive
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.Proper
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.OpenImmersionLowerStar
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.TopologicalInvariance
import WeilConjectures.TraceFormula.OpenClosedTriangle

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Pretriangulated AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ArtinSchreierTrace
open scoped CategoryTheory.Obj CategoryTheory.Functor

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

local notation "𝐐[" l "]" => Profinite.padicAlgClRingObj l

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Specₖ" => Spec (CommRingCat.of k)
local notation "A" => fourierLine k
local notation "B" => fourierBase k
local notation "U" => fourierPuncturedLine k
local notation "j" => fourierPuncturedInclusion k
local notation "i" => fourierOrigin k

private def lowerStarUnitOfIso {X Y : Over Specₖ}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom] (e : X ≅ Y) :
    (boundedConstructibleLowerStar ℓ e.hom).obj (𝟙_ _) ≅ 𝟙_ _ := by
  have : IsProper e.hom.left := inferInstanceAs (IsProper ((Over.forget Specₖ).map e.hom))
  have sq : IsPullback e.inv (𝟙 Y) e.hom (𝟙 Y) :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  have := isIso_boundedConstructibleBaseChange_of_isProper_padicAlgCl ℓ sq
  let T := boundedConstructibleUpperStar 𝐐[ℓ] ℓ e.inv
  exact (boundedConstructibleUpperStarId 𝐐[ℓ] ℓ Y).symm.app _ ≪≫
    (asIso (boundedConstructibleBaseChange ℓ sq.toCommSq)).app _ ≪≫
    (boundedConstructibleLowerStarId ℓ Y).app (T.obj (𝟙_ _)) ≪≫ (Functor.Monoidal.εIso T).symm

private abbrev boundedPuncturedBoundary :=
  boundedConstructibleLowerStar ℓ j ⋙ boundedConstructibleUpperStar 𝐐[ℓ] ℓ i

private abbrev puncturedBoundary :=
  (CondensedRing.lowerStar 𝐐[ℓ] (j).left).rightDerivedFunctor ⋙
    (CondensedRing.upperStar 𝐐[ℓ] (i).left).leftDerivedFunctor

private def puncturedBoundaryObjIso (K : Dᵇc((U).left)⟦𝐐[ℓ]⟧) :
    ((boundedPuncturedBoundary k ℓ).obj K).obj ≅ (puncturedBoundary k ℓ).obj K.obj :=
  (boundedConstructibleUpperStarCompatibility 𝐐[ℓ] ℓ i).app
      ((boundedConstructibleLowerStar ℓ j).obj K) ≪≫
    (CondensedRing.upperStar 𝐐[ℓ] (i).left).leftDerivedFunctor.mapIso
      ((boundedConstructibleLowerStarCompatibility ℓ j).app K)

variable (n : ℕ) [NeZero n]

local notation "π" => puncturedKummerCoverProjection k n
local notation "q" => affineLinePower k n
local notation "ν" => puncturedLinePower k n

set_option maxHeartbeats 600000 in
private def affinePowerOriginLowerStarObjIso (K : Dᵇc((A).left)⟦𝐐[ℓ]⟧) :
    (boundedConstructibleUpperStar 𝐐[ℓ] ℓ i).obj ((boundedConstructibleLowerStar ℓ q).obj K) ≅
      (boundedConstructibleUpperStar 𝐐[ℓ] ℓ i).obj K := by
  let a := affinePowerOriginInclusion k n
  let b := affinePowerOriginProjection k n
  let r := affinePowerOriginSection k n
  let M := (boundedConstructibleUpperStar 𝐐[ℓ] ℓ a).obj K
  let R := boundedConstructibleUpperStar 𝐐[ℓ] ℓ r
  let S := boundedConstructibleLowerStar ℓ b
  let sq := isPullback_affinePowerOrigin k n
  have := isIso_boundedConstructibleBaseChange_of_isProper_padicAlgCl ℓ sq
  have := isIso_unit_boundedConstructibleUpperStarLowerStarAdjunction ℓ r
  have eᵣ : R.obj M ≅ (boundedConstructibleUpperStar 𝐐[ℓ] ℓ i).obj K :=
    (boundedConstructibleUpperStarComp 𝐐[ℓ] ℓ r a).symm.app K ≪≫
      eqToIso (congrArg (fun f ↦ (boundedConstructibleUpperStar 𝐐[ℓ] ℓ f).obj K)
        (affinePowerOriginSection_comp_inclusion k n))
  exact (asIso (boundedConstructibleBaseChange ℓ sq.toCommSq)).app K ≪≫
    S.mapIso ((asIso (boundedConstructibleUpperStarLowerStarAdjunction ℓ r).unit).app M) ≪≫
    (boundedConstructibleLowerStarComp ℓ r b).app (R.obj M) ≪≫
    eqToIso (congrArg (fun f ↦ (boundedConstructibleLowerStar ℓ f).obj (R.obj M))
      (affinePowerOriginSection_comp_projection k n)) ≪≫
    (boundedConstructibleLowerStarId ℓ B).app (R.obj M) ≪≫ eᵣ

set_option maxHeartbeats 650000 in
/-- The boundary of the full finite Kummer pushforward is the boundary
of the constant complex on the covering punctured line. -/
def boundedConstructibleKummerCoverBoundaryIso :
    (boundedPuncturedBoundary k ℓ).obj ((boundedConstructibleLowerStar ℓ π).obj (𝟙_ _)) ≅
      (boundedPuncturedBoundary k ℓ).obj (𝟙_ _) := by
  let e := puncturedKummerCoverIso k n
  let G := boundedConstructibleLowerStar ℓ j
  let I := boundedConstructibleUpperStar 𝐐[ℓ] ℓ i
  let K := G.obj (𝟙_ _)
  have h : e.hom ≫ ν = π := puncturedKummerCoverRoot_comp_power k n
  have eπ : (boundedConstructibleLowerStar ℓ π).obj (𝟙_ _) ≅
      (boundedConstructibleLowerStar ℓ ν).obj (𝟙_ _) :=
    eqToIso (congrArg (fun f ↦ (boundedConstructibleLowerStar ℓ f).obj (𝟙_ _)) h.symm) ≪≫
      (boundedConstructibleLowerStarComp ℓ e.hom ν).symm.app _ ≪≫
      (boundedConstructibleLowerStar ℓ ν).mapIso (lowerStarUnitOfIso k ℓ e)
  have e₀ : G.obj ((boundedConstructibleLowerStar ℓ ν).obj (𝟙_ _)) ≅
      (boundedConstructibleLowerStar ℓ q).obj K :=
    (boundedConstructibleLowerStarComp ℓ ν j).app _ ≪≫
      eqToIso (congrArg (fun f ↦ (boundedConstructibleLowerStar ℓ f).obj (𝟙_ _))
        (puncturedLinePower_comp_inclusion k n)) ≪≫
      (boundedConstructibleLowerStarComp ℓ j q).symm.app _
  exact (boundedPuncturedBoundary k ℓ).mapIso eπ ≪≫ I.mapIso e₀ ≪≫
    affinePowerOriginLowerStarObjIso k ℓ n K

variable {ζ₀ : k} (hζ₀ : IsPrimitiveRoot ζ₀ n)

private abbrev puncturedModules := Mod (Sheaf (Scheme.ProEt.topology (U).left) Ab.{u + 1})
  (condensedRingObj 𝐐[ℓ] (U).left)

private abbrev boundaryInDegreeZero :=
  DerivedCategory.singleFunctor (puncturedModules k ℓ) 0 ⋙ puncturedBoundary k ℓ

set_option maxHeartbeats 500000 in
private def kummerBoundaryPushforwardObjIso :
    ((boundedPuncturedBoundary k ℓ).obj
      ((boundedConstructibleLowerStar ℓ π).obj (𝟙_ _))).obj ≅
      (boundaryInDegreeZero k ℓ).obj (kummerPushforward k ℓ n) := by
  let C := puncturedKummerCoverOver k n
  let G := CondensedRing.lowerStar 𝐐[ℓ] (π).left
  let M := Mod (Sheaf (Scheme.ProEt.topology C.left) Ab.{u + 1}) (condensedRingObj 𝐐[ℓ] C.left)
  have : Etale (π).left :=
    (Scheme.kummerFiniteEtale (kummerExponent_isUnit_section U hζ₀)
      (gmCoordinate_isUnit k)).obj.prop
  let := preservesFiniteColimits_lowerStar_of_isFinite 𝐐[ℓ] (π).left
  let e : ((boundedConstructibleLowerStar ℓ π).obj (𝟙_ _)).obj ≅
      (DerivedCategory.singleFunctor _ 0).obj (kummerPushforward k ℓ n) :=
    (boundedConstructibleLowerStarCompatibility ℓ π).app _ ≪≫
    G.rightDerivedFunctor.mapIso (DerivedCategory.singleFunctorObjUnitIso M).symm ≪≫
    G.rightDerivedFunctorIsoMapDerivedCategory.app _ ≪≫ (G.mapDerivedCategorySingleFunctor 0).app _
  exact puncturedBoundaryObjIso k ℓ _ ≪≫ (puncturedBoundary k ℓ).mapIso e

set_option maxHeartbeats 700000 in
/-- The arithmetic boundary complex of a nontrivial Kummer character is zero. -/
theorem isZero_kummerLineBoundary
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) (hχ : χ ≠ 1) :
    IsZero ((boundaryInDegreeZero k ℓ).obj (kummerLine k ℓ n hζ₀ χ)) := by
  let F := boundaryInDegreeZero k ℓ
  let S := DerivedCategory.singleFunctor (puncturedModules k ℓ) 0
  let R := (CondensedRing.lowerStar 𝐐[ℓ] (j).left).rightDerivedFunctor
  let T := (CondensedRing.upperStar 𝐐[ℓ] (i).left).leftDerivedFunctor
  let : S.Additive := inferInstanceAs ((DerivedCategory.singleFunctor (puncturedModules k ℓ) 0).Additive)
  let : R.Additive := Functor.additive_rightDerivedFunctor _
  let : T.Additive := (derivedUpperStarLowerStarAdjunction 𝐐[ℓ] (i).left).left_adjoint_additive
  let L := (boundedPuncturedBoundary k ℓ).obj (𝟙_ _)
  let I := (boundedConstructible (condensedRingObj 𝐐[ℓ] Specₖ)).ι
  let e₀ : L.obj ≅ F.obj (condensedUnit 𝐐[ℓ] (U).left) :=
    puncturedBoundaryObjIso k ℓ _ ≪≫ (puncturedBoundary k ℓ).mapIso
      (DerivedCategory.singleFunctorObjUnitIso (puncturedModules k ℓ)).symm
  let e₁ : L.obj ≅ F.obj (kummerPushforward k ℓ n) :=
    I.mapIso (boundedConstructibleKummerCoverBoundaryIso k ℓ n).symm ≪≫
      kummerBoundaryPushforwardObjIso k ℓ n hζ₀
  let e := e₀.symm ≪≫ e₁
  let K : (boundedConstructible (condensedRingObj 𝐐[ℓ] Specₖ)).FullSubcategory :=
    ⟨F.obj (kummerPushforward k ℓ n), (boundedConstructible _).prop_of_iso e₁ L.property⟩
  let r₀ := (kummerRegularRetract k ℓ n hζ₀).map F
  let r₁ := (kummerModuleRetract k ℓ n hζ₀ χ).map F
  let f : K ⟶ K := ObjectProperty.homMk (e.inv ≫ r₀.i)
  let hf : IsSplitMono f := ⟨⟨ObjectProperty.homMk (r₀.r ≫ e.hom), by
    apply ObjectProperty.hom_ext
    change (e.inv ≫ r₀.i) ≫ r₀.r ≫ e.hom = 𝟙 _
    rw [Category.assoc, r₀.retract_assoc, e.inv_hom_id]⟩⟩
  have : IsIso f := (@constructiblePointSplitMonoIso ℓ _ k _ K f hf).isIso_hom
  have : IsIso (e.inv ≫ r₀.i) := inferInstanceAs (IsIso (I.map f))
  have he : e.hom ≫ (e.inv ≫ r₀.i) = r₀.i := e.hom_inv_id_assoc r₀.i
  have : IsIso r₀.i := he ▸ inferInstanceAs (IsIso (e.hom ≫ (e.inv ≫ r₀.i)))
  have h : r₀.i ≫ r₁.r = 0 := by
    change F.map (kummerRegularRetract k ℓ n hζ₀).i ≫
      F.map (kummerModuleRetract k ℓ n hζ₀ χ).r = 0
    rw [← F.map_comp, kummerRetracts_orthogonal k ℓ n hζ₀ χ hχ]
    change T.map (R.map (S.map 0)) = 0
    rw [S.map_zero, R.map_zero, T.map_zero]
  have hr : r₁.r = 0 := (cancel_epi r₀.i).mp (h.trans comp_zero.symm)
  rw [IsZero.iff_id_eq_zero, ← r₁.retract, hr, comp_zero]

set_option maxHeartbeats 650000 in
/-- The nontrivial Kummer extension is clean at the arithmetic origin. -/
def arithmeticKummerCleanIso
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) (hχ : χ ≠ 1) :
    (CondensedRing.lowerStar 𝐐[ℓ] (puncturedLineInclusion k)).rightDerivedFunctor.obj
      ((DerivedCategory.singleFunctor _ 0).obj (kummerLine k ℓ n hζ₀ χ)) ≅
    (rightDerivedLowerShriekOfCompactification 𝐐[ℓ]
      (Compactification.ofIsOpenImmersion (puncturedLineInclusion k))).obj
      ((DerivedCategory.singleFunctor _ 0).obj (kummerLine k ℓ n hζ₀ χ)) := by
  let K := boundedConstructibleKummerLine k ℓ n hζ₀ χ
  let R := boundedConstructibleLowerStar ℓ j
  let S := boundedConstructibleLowerShriek ℓ j
  let J := (boundedConstructible (condensedRingObj 𝐐[ℓ] (A).left)).ι
  let c := Compactification.ofIsOpenImmersion (puncturedLineInclusion k)
  have hz : IsZero ((boundedPuncturedBoundary k ℓ).obj K) := by
    have ha := (isZero_kummerLineBoundary k ℓ n hζ₀ χ hχ).of_iso (puncturedBoundaryObjIso k ℓ K)
    rw [IsZero.iff_id_eq_zero] at ha ⊢
    exact ObjectProperty.hom_ext _ ha
  let b := boundedConstructibleLowerShriekUpperStarAdjunction_padicAlgCl ℓ j
  have : IsIso (b.counit.app (R.obj K)) := by
    have : IsClosedImmersion (i).left := inferInstanceAs (IsClosedImmersion (affineLine.zero k))
    obtain ⟨δ, hδ⟩ := exists_distTriang_openClosed_boundedConstructible ℓ
      («j» := j) («i» := i) (isCompl_fourierOrigin_punctured k).symm (R.obj K)
    exact (Triangle.isZero₃_iff_isIso₁ _ hδ).1 ((boundedConstructibleLowerStar ℓ i).map_isZero hz)
  let a := boundedConstructibleUpperStarLowerStarAdjunction ℓ j
  have : IsIso a.counit := isIso_counit_of_isOpenImmersion_of_lowerStarCompatibility
    𝐐[ℓ] (j).left a (boundedConstructibleLowerStarCompatibility ℓ j)
  exact ((boundedConstructibleLowerStarCompatibility ℓ j).app K).symm ≪≫
    J.mapIso ((asIso (b.counit.app (R.obj K))).symm ≪≫ S.mapIso ((asIso a.counit).app K) ≪≫
      (boundedConstructibleLowerShriekOfCompactificationIso'_padicAlgCl ℓ
        (compactificationOverField j) c).app K) ≪≫
    (boundedConstructibleLowerShriekOfCompactificationCompatibility ℓ (f := j) c).app K

end Langlands.Henniart.Laumon
