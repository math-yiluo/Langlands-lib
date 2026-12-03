import Langlands.Correspondence.Laumon.SpecializationConeRestriction
import Langlands.CategoryTheory.TriangleMates
import WeilConjectures.CategoryTheory.ModuleObjects.DerivedExtendScalarsTriangulated

/-!
# Derived extension of scalars on specialization cone triangles
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Pretriangulated
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

attribute [-instance] AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalHasDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidal
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidalStruct
attribute [-instance] CategoryTheory.Mod.instPreadditive

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

local instance (Z : Scheme.{u}) : SymmetricCategory (Sheaf (ProEt.topology Z) Ab.{u + 1}) :=
  Langlands.Henniart.Laumon.proEtSheafSymmetricCategory Z

variable {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
  [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]

/-- Derived extension of scalars on a pro-étale derived category is left adjoint to restriction
of scalars, with both functors commuting with shifts. -/
abbrev coefficientAdjunction (Z : Scheme.{u}) :=
  Mod.derivedExtendMapDerivedCategoryAdjunction (coefficientMap a Z)

variable {U V : Scheme.{u}} (p : U ⟶ V)

/-- The direct-image comparison is the inverse mate of the inverse of the commutation
isomorphism for restriction of scalars. -/
theorem mateEquiv_derivedUpperStarExtendScalarsPushHom :
    mateEquiv (coefficientAdjunction a U) (coefficientAdjunction a V)
      (derivedUpperStarExtendScalarsPushHom a p) = (derivedLowerStarRestrictionIso a p).inv := by
  unfold derivedUpperStarExtendScalarsPushHom
  rw [← conjugateEquiv_comp_eq_mateEquiv_mateEquiv]
  exact (conjugateIsoEquiv_apply_hom _ _ (derivedUpperStarExtendScalarsIso a p).symm).symm.trans
    (congrArg Iso.hom (conjugateIsoEquiv_iso_symm _ _ _))

end AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open Langlands.DerivedCone
open CategoryTheory.Functor CategoryTheory.TwoSquare

local instance (Z : Scheme.{u}) : SymmetricCategory (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1}) :=
  proEtSheafSymmetricCategory Z

variable {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
  [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]
  {T S G : Scheme.{u}} (i : S ⟶ T) (j : G ⟶ T) [WeaklyEtale j]

/-- The comparison of unit cone triangles under derived extension of coefficients. It is the
inverse mate of the inverse of the corresponding restriction isomorphism. -/
def specializationConeExtendScalars :
    derivedConeTriangle (genUnit Λ i j) ⋙ (L(Mod.extendScalars (coefficientMap a S))).mapTriangle ⟶
      L(Mod.extendScalars (coefficientMap a T)) ⋙ derivedConeTriangle (genUnit Λ' i j) :=
  (mateEquiv (coefficientAdjunction a T) (mapTriangleAdjunction (coefficientAdjunction a S))).symm
    (specializationConeRestrictionIso a i j).inv

/-- The second vertex of the derived extension exchange pastes the commutations with special
pullback, generic pushforward and generic pullback. -/
abbrev extendSpecializationSnd :=
  whiskerLeft (L((j)^*⟦Λ⟧) ⋙ R((j)_*⟦Λ⟧)) (derivedUpperStarExtendScalarsIso a i).hom ≫
    whiskerRight (whiskerLeft L((j)^*⟦Λ⟧) (derivedUpperStarExtendScalarsPushHom a j) ≫
      whiskerRight (derivedUpperStarExtendScalarsIso a j).hom R((j)_*⟦Λ'⟧)) L((i)^*⟦Λ'⟧)

/-- The restriction isomorphism on nearby complexes. -/
abbrev restrictionSpecializationSndIso :
    (L((j)^*⟦Λ'⟧) ⋙ R((j)_*⟦Λ'⟧) ⋙ L((i)^*⟦Λ'⟧)) ⋙ D(Mod.comap (coefficientMap a S)) ≅
      D(Mod.comap (coefficientMap a T)) ⋙ L((j)^*⟦Λ⟧) ⋙ R((j)_*⟦Λ⟧) ⋙ L((i)^*⟦Λ⟧) :=
  isoWhiskerLeft (L((j)^*⟦Λ'⟧) ⋙ R((j)_*⟦Λ'⟧)) (restrictionUpperStarIso a i) ≪≫
    isoWhiskerRight (isoWhiskerLeft L((j)^*⟦Λ'⟧) (derivedLowerStarRestrictionIso a j) ≪≫
      isoWhiskerRight (restrictionUpperStarIso a j) R((j)_*⟦Λ⟧)) L((i)^*⟦Λ⟧)

omit [WeaklyEtale j] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- The comparison on nearby complexes is the mate of the inverse of the pasted restriction
isomorphism. -/
theorem mateEquiv_extendSpecializationSnd :
    mateEquiv (G := L((j)^*⟦Λ⟧) ⋙ R((j)_*⟦Λ⟧) ⋙ L((i)^*⟦Λ⟧))
      (H := L((j)^*⟦Λ'⟧) ⋙ R((j)_*⟦Λ'⟧) ⋙ L((i)^*⟦Λ'⟧))
      (coefficientAdjunction a T) (coefficientAdjunction a S) (extendSpecializationSnd a i j) =
      (restrictionSpecializationSndIso a i j).inv := by
  have hp := mateEquiv_derivedUpperStarExtendScalarsIso_hom a j
  have hr := mateEquiv_derivedUpperStarExtendScalarsIso_hom a i
  rw [← Iso.symm_inv (derivedComapLeftDerivedUpperStarIso a j), ← restrictionUpperStarIso_eq] at hp
  rw [← Iso.symm_inv (derivedComapLeftDerivedUpperStarIso a i), ← restrictionUpperStarIso_eq] at hr
  exact mateEquiv_paste_inv_three (coefficientAdjunction a T) (coefficientAdjunction a G)
    (coefficientAdjunction a T) (coefficientAdjunction a S)
    (derivedUpperStarExtendScalarsIso a j).hom (derivedUpperStarExtendScalarsPushHom a j)
    (derivedUpperStarExtendScalarsIso a i).hom (restrictionUpperStarIso a j)
    (derivedLowerStarRestrictionIso a j) (restrictionUpperStarIso a i) hp
    (mateEquiv_derivedUpperStarExtendScalarsPushHom a j) hr

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- On the first vertex the comparison of unit cone triangles is the coefficient comparison
for derived special pullback. -/
theorem specializationConeExtendScalars_hom₁
    (K : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology T) Ab.{u + 1}) (condensedRingObj Λ T))) :
    (L(Mod.extendScalars (coefficientMap a S))).map
        ((unitConeπ₁Iso (upperStarLowerStarAdjunction Λ j)
          (asIso ((i)^*⟦Λ⟧).leftDerivedFunctorCounit)).inv.app K) ≫
      ((specializationConeExtendScalars a i j).app K).hom₁ ≫
      (unitConeπ₁Iso (upperStarLowerStarAdjunction Λ' j)
        (asIso ((i)^*⟦Λ'⟧).leftDerivedFunctorCounit)).hom.app
          ((L(Mod.extendScalars (coefficientMap a T))).obj K) =
      (derivedUpperStarExtendScalarsIso a i).hom.app K := by
  let s := coefficientAdjunction a T
  let t := coefficientAdjunction a S
  let e := unitConeπ₁Iso (upperStarLowerStarAdjunction Λ j)
    (asIso ((i)^*⟦Λ⟧).leftDerivedFunctorCounit)
  let d := unitConeπ₁Iso (upperStarLowerStarAdjunction Λ' j)
    (asIso ((i)^*⟦Λ'⟧).leftDerivedFunctorCounit)
  let β := isoWhiskerRight (specializationConeRestrictionIso a i j) Triangle.π₁
  have h := inverseMate_app_of_identifications s t e d β (restrictionUpperStarIso a i)
    (specializationConeRestriction_hom₁ a i j) K
  have hm := mateEquiv_derivedUpperStarExtendScalarsIso_hom a i
  rw [← Iso.symm_inv (derivedComapLeftDerivedUpperStarIso a i), ← restrictionUpperStarIso_eq] at hm
  have hx := NatTrans.congr_app (((mateEquiv s t).symm_apply_eq).2 hm.symm) K
  rw [hx] at h
  have hh := triangleMate_hom₁ s t (specializationConeRestrictionIso a i j).inv K
  exact (congrArg (fun m => (L(Mod.extendScalars (coefficientMap a S))).map (e.inv.app K) ≫
    m ≫ d.hom.app ((L(Mod.extendScalars (coefficientMap a T))).obj K)) hh).trans h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- On the second vertex the comparison is the coefficient comparison for nearby cycles. -/
theorem specializationConeExtendScalars_hom₂
    (K : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology T) Ab.{u + 1}) (condensedRingObj Λ T))) :
    (L(Mod.extendScalars (coefficientMap a S))).map
        ((unitConeπ₂Iso (upperStarLowerStarAdjunction Λ j)
          (asIso ((i)^*⟦Λ⟧).leftDerivedFunctorCounit)
          (asIso ((j)^*⟦Λ⟧).leftDerivedFunctorCounit)).inv.app K) ≫
      ((specializationConeExtendScalars a i j).app K).hom₂ ≫
      (unitConeπ₂Iso (upperStarLowerStarAdjunction Λ' j)
        (asIso ((i)^*⟦Λ'⟧).leftDerivedFunctorCounit)
        (asIso ((j)^*⟦Λ'⟧).leftDerivedFunctorCounit)).hom.app
          ((L(Mod.extendScalars (coefficientMap a T))).obj K) =
      (extendSpecializationSnd a i j).app K := by
  let s := coefficientAdjunction a T
  let t := coefficientAdjunction a S
  let e := unitConeπ₂Iso (upperStarLowerStarAdjunction Λ j)
    (asIso ((i)^*⟦Λ⟧).leftDerivedFunctorCounit) (asIso ((j)^*⟦Λ⟧).leftDerivedFunctorCounit)
  let d := unitConeπ₂Iso (upperStarLowerStarAdjunction Λ' j)
    (asIso ((i)^*⟦Λ'⟧).leftDerivedFunctorCounit) (asIso ((j)^*⟦Λ'⟧).leftDerivedFunctorCounit)
  let β := isoWhiskerRight (specializationConeRestrictionIso a i j) Triangle.π₂
  have h := inverseMate_app_of_identifications s t e d β (restrictionSpecializationSndIso a i j)
    (specializationConeRestriction_hom₂ a i j) K
  have hx := NatTrans.congr_app (((mateEquiv s t).symm_apply_eq).2
    (mateEquiv_extendSpecializationSnd a i j).symm) K
  rw [hx] at h
  have hh := triangleMate_hom₂ s t (specializationConeRestrictionIso a i j).inv K
  exact (congrArg (fun m => (L(Mod.extendScalars (coefficientMap a S))).map (e.inv.app K) ≫
    m ≫ d.hom.app ((L(Mod.extendScalars (coefficientMap a T))).obj K)) hh).trans h

end Langlands.Henniart.Laumon
