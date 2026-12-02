import Langlands.Cohomology.TopologicalDerivedSections
import Langlands.Cohomology.DerivedPlusExactSourceComposition
import Langlands.Cohomology.DerivedPlusExactSourceNaturality
import Langlands.Cohomology.DerivedPlusNaturality
import Langlands.Geometry.FormalGroup.DeligneLatticeBaseChange

/-! # Pullback on ordinary cohomology of topological module sheaves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Cohomology.TopologicalDerivedSections

open Langlands.Cohomology.DerivedPlusExactSource

attribute [local instance] HasDerivedCategory.standard

variable {X Y Z : TopCat.{u}} (R : Type u) [CommRing R]

local notation "Γ₀" T:max => Langlands.Sheaf.CompactSupport.globalSections (X := T) (R := R)
set_option hygiene false in
local notation "invImage" f:max => TopCat.Sheaf.pullback (ModuleCat.{u} R) f
set_option hygiene false in
local notation "dirImage" f:max => TopCat.Sheaf.pushforward (ModuleCat.{u} R) f
set_option hygiene false in
local notation "imageAdj" f:max => TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} R) f

/-- Pullback of global sections along a continuous map, with coefficients in the inverse image. -/
def sectionsPullback (f : X ⟶ Y) : Γ₀ Y ⟶ (invImage f) ⋙ Γ₀ X where
  app A := (Γ₀ Y).map ((imageAdj f).unit.app A)
  naturality _ _ a := by
    change (Γ₀ Y).map a ≫ (Γ₀ Y).map ((imageAdj f).unit.app _) =
      (Γ₀ Y).map ((imageAdj f).unit.app _) ≫ (Γ₀ Y).map ((dirImage f).map ((invImage f).map a))
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (Γ₀ Y).map ((imageAdj f).unit.naturality a)

/-- Inverse-image comparison for the identity continuous map. -/
def inverseImageIdIso (X : TopCat.{u}) : invImage (𝟙 X) ≅ 𝟭 (ModuleSheaf X R) :=
  (imageAdj (𝟙 X)).leftAdjointUniq Adjunction.id

/-- Composition of inverse images, using the canonical direct-image composition. -/
def inverseImageCompIso (f : X ⟶ Y) (g : Z ⟶ X) :
    (invImage f) ⋙ (invImage g) ≅ invImage (g ≫ f) :=
  ((imageAdj f).comp (imageAdj g)).leftAdjointUniq (imageAdj (g ≫ f))

private theorem sectionsPullback_id (X : TopCat.{u}) :
    sectionsPullback R (𝟙 X) ≫
      Functor.whiskerRight (inverseImageIdIso R X).hom (Γ₀ X) = (Functor.leftUnitor (Γ₀ X)).inv := by
  apply NatTrans.ext
  funext A
  change (Γ₀ X).map ((imageAdj (𝟙 X)).unit.app A) ≫
    (Γ₀ X).map ((dirImage (𝟙 X)).map ((inverseImageIdIso R X).hom.app A)) = 𝟙 _
  rw [← Functor.map_comp, ← (Γ₀ X).map_id]
  exact congrArg (Γ₀ X).map
    (Adjunction.unit_leftAdjointUniq_hom_app (imageAdj (𝟙 X)) Adjunction.id A)

private theorem sectionsPullback_comp (f : X ⟶ Y) (g : Z ⟶ X) :
    sectionsPullback R f ≫ Functor.whiskerLeft (invImage f) (sectionsPullback R g) ≫
      Functor.whiskerRight (inverseImageCompIso R f g).hom (Γ₀ Z) =
    sectionsPullback R (g ≫ f) := by
  apply NatTrans.ext
  funext A
  change (Γ₀ Y).map ((imageAdj f).unit.app A) ≫
    (Γ₀ Y).map ((dirImage f).map ((imageAdj g).unit.app ((invImage f).obj A))) ≫
    (Γ₀ Y).map ((dirImage f).map ((dirImage g).map
      ((inverseImageCompIso R f g).hom.app A))) =
    (Γ₀ Y).map ((imageAdj (g ≫ f)).unit.app A)
  rw [← Functor.map_comp_assoc, ← Functor.map_comp]
  have h :=
    Adjunction.unit_leftAdjointUniq_hom_app ((imageAdj f).comp (imageAdj g)) (imageAdj (g ≫ f)) A
  rw [Adjunction.comp_unit_app] at h
  exact congrArg (Γ₀ Y).map h

private def complexPullback (f : X ⟶ Y) :
    DerivedPlus.derivedComplex (Γ₀ Y) ⟶ (invImage f) ⋙ DerivedPlus.derivedComplex (Γ₀ X) :=
  derivedComplexComparison (invImage f) (Γ₀ Y) (Γ₀ X) (sectionsPullback R f)

private theorem complexPullback_id (X : TopCat.{u}) :
    complexPullback R (𝟙 X) ≫ Functor.whiskerRight (inverseImageIdIso R X).hom
      (DerivedPlus.derivedComplex (Γ₀ X)) = (Functor.leftUnitor _).inv := by
  rw [complexPullback, derivedComplexComparison_whiskerRight, sectionsPullback_id,
    derivedComplexComparison_id]

private theorem complexPullback_comp (f : X ⟶ Y) (g : Z ⟶ X) :
    complexPullback R f ≫ Functor.whiskerLeft (invImage f) (complexPullback R g) ≫
      Functor.whiskerRight (inverseImageCompIso R f g).hom (DerivedPlus.derivedComplex (Γ₀ Z)) =
    complexPullback R (g ≫ f) := by
  rw [← Category.assoc, complexPullback, complexPullback, derivedComplexComparison_comp,
    derivedComplexComparison_whiskerRight, Category.assoc, sectionsPullback_comp]
  rfl

/-- The pullback of ordinary cohomology to the inverse-image sheaf. It is the cohomology
of the derived comparison along the exact inverse-image functor. -/
def cohomologyPullback (f : X ⟶ Y) (n : ℕ) :
    ordinaryCohomology Y R n ⟶ (invImage f) ⋙ ordinaryCohomology X R n :=
  let H := DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} R) (n : ℤ)
  (DerivedPlus.homologyNatIso (Γ₀ Y) n).inv ≫
    Functor.whiskerRight (complexPullback R f) H ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (invImage f) (DerivedPlus.homologyNatIso (Γ₀ X) n).hom

private theorem cohomologyPullback_app_eq (f : X ⟶ Y) (n : ℕ) (A : ModuleSheaf Y R) :
    (cohomologyPullback R f n).app A =
      (DerivedPlus.homologyNatIso (Γ₀ Y) n).inv.app A ≫
        (DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} R) (n : ℤ)).map
          ((complexPullback R f).app A) ≫
        (DerivedPlus.homologyNatIso (Γ₀ X) n).hom.app ((invImage f).obj A) := rfl

@[reassoc]
theorem cohomologyPullback_id (X : TopCat.{u}) (n : ℕ) (A : ModuleSheaf X R) :
    (cohomologyPullback R (𝟙 X) n).app A ≫
      (ordinaryCohomology X R n).map ((inverseImageIdIso R X).hom.app A) = 𝟙 _ := by
  let e := DerivedPlus.homologyNatIso (Γ₀ X) n
  let H := DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} R) (n : ℤ)
  change e.inv.app A ≫ H.map ((complexPullback R (𝟙 X)).app A) ≫
    e.hom.app ((invImage (𝟙 X)).obj A) ≫ ((Γ₀ X).rightDerived n).map
      ((inverseImageIdIso R X).hom.app A) = 𝟙 _
  rw [← e.hom.naturality]
  change e.inv.app A ≫ H.map ((complexPullback R (𝟙 X)).app A) ≫
    H.map ((DerivedPlus.derivedComplex (Γ₀ X)).map ((inverseImageIdIso R X).hom.app A)) ≫
    e.hom.app A = 𝟙 _
  rw [← Functor.map_comp_assoc]
  have h := congr_app (complexPullback_id R X) A
  change (complexPullback R (𝟙 X)).app A ≫
    (DerivedPlus.derivedComplex (Γ₀ X)).map ((inverseImageIdIso R X).hom.app A) = 𝟙 _ at h
  simp [h]

@[reassoc]
theorem cohomologyPullback_comp (f : X ⟶ Y) (g : Z ⟶ X) (n : ℕ) (A : ModuleSheaf Y R) :
    (cohomologyPullback R f n).app A ≫
      (cohomologyPullback R g n).app ((invImage f).obj A) ≫
      (ordinaryCohomology Z R n).map ((inverseImageCompIso R f g).hom.app A) =
    (cohomologyPullback R (g ≫ f) n).app A := by
  let eY := DerivedPlus.homologyNatIso (Γ₀ Y) n
  let eZ := DerivedPlus.homologyNatIso (Γ₀ Z) n
  let H := DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} R) (n : ℤ)
  unfold ordinaryCohomology
  simp only [cohomologyPullback_app_eq, Category.assoc, Iso.hom_inv_id_app_assoc]
  change eY.inv.app A ≫ H.map ((complexPullback R f).app A) ≫
    H.map ((complexPullback R g).app ((invImage f).obj A)) ≫
    eZ.hom.app ((invImage g).obj ((invImage f).obj A)) ≫
    ((Γ₀ Z).rightDerived n).map ((inverseImageCompIso R f g).hom.app A) =
    eY.inv.app A ≫ H.map ((complexPullback R (g ≫ f)).app A) ≫
    eZ.hom.app ((invImage (g ≫ f)).obj A)
  rw [← eZ.hom.naturality]
  change eY.inv.app A ≫ H.map ((complexPullback R f).app A) ≫
    H.map ((complexPullback R g).app ((invImage f).obj A)) ≫
    H.map ((DerivedPlus.derivedComplex (Γ₀ Z)).map ((inverseImageCompIso R f g).hom.app A)) ≫
    eZ.hom.app ((invImage (g ≫ f)).obj A) = _
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  have h := congr_app (complexPullback_comp R f g) A
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app] at h
  rw [Category.assoc, h]

/-- Pullback with a coefficient map from the inverse image of the original sheaf. -/
def cohomologyPullbackMap (f : X ⟶ Y) (n : ℕ) {A : ModuleSheaf Y R} {B : ModuleSheaf X R}
    (a : (invImage f).obj A ⟶ B) :
    (ordinaryCohomology Y R n).obj A ⟶ (ordinaryCohomology X R n).obj B :=
  (cohomologyPullback R f n).app A ≫ (ordinaryCohomology X R n).map a

/-- Composition of cohomology pullbacks with inverse-image coefficient maps. -/
theorem cohomologyPullbackMap_comp (f : X ⟶ Y) (g : Z ⟶ X) (n : ℕ)
    {A : ModuleSheaf Y R} {B : ModuleSheaf X R} {C : ModuleSheaf Z R}
    (a : (invImage f).obj A ⟶ B) (b : (invImage g).obj B ⟶ C) :
    cohomologyPullbackMap R f n a ≫ cohomologyPullbackMap R g n b =
      cohomologyPullbackMap R (g ≫ f) n
        ((inverseImageCompIso R f g).inv.app A ≫ (invImage g).map a ≫ b) := by
  have hn := (cohomologyPullback R g n).naturality a
  dsimp only [Functor.comp_map, Functor.comp_obj] at hn
  simp only [cohomologyPullbackMap, ← cohomologyPullback_comp R f g n A,
    Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc (ordinaryCohomology Z R n) ((inverseImageCompIso R f g).hom.app A),
    Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp, reassoc_of% hn]

/-- Pullback with a coefficient map into the direct image of the new sheaf. -/
def cohomologyPushforwardMap (f : X ⟶ Y) (n : ℕ) {A : ModuleSheaf Y R} {B : ModuleSheaf X R}
    (a : A ⟶ (dirImage f).obj B) :
    (ordinaryCohomology Y R n).obj A ⟶ (ordinaryCohomology X R n).obj B :=
  cohomologyPullbackMap R f n (((imageAdj f).homEquiv _ _).symm a)

@[simp] theorem cohomologyPushforwardMap_id (X : TopCat.{u}) (n : ℕ)
    (A : ModuleSheaf X R) :
    cohomologyPushforwardMap R (𝟙 X) n (𝟙 A) = 𝟙 _ := by
  have h : ((imageAdj (𝟙 X)).homEquiv _ _).symm (𝟙 A) = (inverseImageIdIso R X).hom.app A := by
    apply ((imageAdj (𝟙 X)).homEquiv _ _).injective
    rw [Equiv.apply_symm_apply]
    exact (Adjunction.homEquiv_leftAdjointUniq_hom_app (imageAdj (𝟙 X)) Adjunction.id A).symm
  rw [cohomologyPushforwardMap, h]
  exact cohomologyPullback_id R X n A

/-- Successive cohomology pullbacks compose with the composite direct-image coefficient map. -/
theorem cohomologyPushforwardMap_comp (f : X ⟶ Y) (g : Z ⟶ X) (n : ℕ)
    {A : ModuleSheaf Y R} {B : ModuleSheaf X R} {C : ModuleSheaf Z R}
    (a : A ⟶ (dirImage f).obj B) (b : B ⟶ (dirImage g).obj C) :
    cohomologyPushforwardMap R f n a ≫ cohomologyPushforwardMap R g n b =
      cohomologyPushforwardMap R (g ≫ f) n (a ≫ (dirImage f).map b) := by
  let a' := ((imageAdj f).homEquiv _ _).symm a
  let b' := ((imageAdj g).homEquiv _ _).symm b
  let c' := ((imageAdj (g ≫ f)).homEquiv A C).symm (a ≫ (dirImage f).map b)
  change cohomologyPullbackMap R f n a' ≫ cohomologyPullbackMap R g n b' =
    cohomologyPullbackMap R (g ≫ f) n c'
  rw [cohomologyPullbackMap_comp]
  congr 1
  apply (Iso.inv_comp_eq ((inverseImageCompIso R f g).app A)).mpr
  apply (((imageAdj f).comp (imageAdj g)).homEquiv _ _).injective
  calc
    (((imageAdj f).comp (imageAdj g)).homEquiv _ _) ((invImage g).map a' ≫ b') =
        a ≫ (dirImage f).map b := by
      rw [Adjunction.comp_homEquiv]
      change ((imageAdj f).homEquiv _ _)
        (((imageAdj g).homEquiv _ _) ((invImage g).map a' ≫ b')) = _
      rw [(imageAdj g).homEquiv_naturality_left a' b',
        show ((imageAdj g).homEquiv B C) b' = b from Equiv.apply_symm_apply _ _]
      rw [(imageAdj f).homEquiv_naturality_right a' b]
      exact congrArg (· ≫ (dirImage f).map b) (Equiv.apply_symm_apply _ _)
    _ = (((imageAdj f).comp (imageAdj g)).homEquiv _ _)
        ((inverseImageCompIso R f g).hom.app A ≫ c') := by
      symm
      rw [Adjunction.homEquiv_naturality_right]
      rw [inverseImageCompIso, Adjunction.homEquiv_leftAdjointUniq_hom_app]
      change ((imageAdj (g ≫ f)).homEquiv A C) c' = _
      exact Equiv.apply_symm_apply _ _

end Langlands.Cohomology.TopologicalDerivedSections
