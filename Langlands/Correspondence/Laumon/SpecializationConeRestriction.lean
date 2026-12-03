import Langlands.Correspondence.Laumon.ChartConeAction
import Langlands.Correspondence.Laumon.DerivedRestrictionPushforward
import Langlands.CategoryTheory.DerivedExactSquareComputation

/-!
# Restriction of scalars on specialization cone triangles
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

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open Langlands.DerivedCone
open CategoryTheory.Functor

variable {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
  [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]

section Pullback

variable {U V : Scheme.{u}} (p : U ⟶ V)

/-- The pullback comparison with restriction of scalars, read in the direction of the cone
exchange. -/
abbrev restrictionUpperStarIso :
    L((p)^*⟦Λ'⟧) ⋙ D(Mod.comap (coefficientMap a U)) ≅
      D(Mod.comap (coefficientMap a V)) ⋙ L((p)^*⟦Λ⟧) :=
  exactSquareTransport (comapUpperStarIso a p)
    (leftDerivedUpperStarIsoMapDerivedCategory Λ' p) (leftDerivedUpperStarIsoMapDerivedCategory Λ p)

/-- The pullback comparison of the cone exchange is the inverse of the pullback comparison
used for the coefficient extension adjunction. -/
theorem restrictionUpperStarIso_eq : restrictionUpperStarIso a p =
    (derivedComapLeftDerivedUpperStarIso a p).symm := by
  unfold restrictionUpperStarIso exactSquareTransport derivedComapLeftDerivedUpperStarIso
  rw [mapDerivedCategorySquareIso_symm]
  ext : 1
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Category.assoc,
    isoWhiskerLeft_inv, isoWhiskerRight_inv, isoWhiskerLeft_hom, isoWhiskerRight_hom]
  rfl

/-- The comparison of pullback and restriction of scalars is induced by `comapUpperStarIso`
on complexes. -/
theorem fstRealization_restrictionUpperStarIso : FstRealization (comapUpperStarIso a p).hom
    (asIso ((p)^*⟦Λ'⟧).leftDerivedFunctorCounit) (asIso ((p)^*⟦Λ⟧).leftDerivedFunctorCounit)
    (Mod.comap (coefficientMap a V)).mapDerivedCategoryFactors
    (Mod.comap (coefficientMap a U)).mapDerivedCategoryFactors
    (restrictionUpperStarIso a p).hom :=
  fstRealization_exactSquareTransport (comapUpperStarIso a p)
    (leftDerivedUpperStarIsoMapDerivedCategory Λ' p) (leftDerivedUpperStarIsoMapDerivedCategory Λ p)
    _ _ (((p)^*⟦Λ'⟧).leftDerivedFunctorIsoMapDerivedCategory_hom_fac)
    (((p)^*⟦Λ⟧).leftDerivedFunctorIsoMapDerivedCategory_hom_fac)

end Pullback

section Cones

variable {T S G : Scheme.{u}} (i : S ⟶ T) (j : G ⟶ T)

/-- The second vertex of the restriction exchange on the modules of a scheme. -/
abbrev restrictionSpecializationSnd :=
  unitExchangeSnd (upperStarLowerStarAdjunction Λ' j) (upperStarLowerStarAdjunction Λ j)
    (comapUpperStarIso a i).hom (comapUpperStarIso a j).symm

/-- The exchange of unit cone triangles along restriction of scalars, computed on
K-injective representatives before restricting the scalars. -/
def specializationConeRestriction :
    derivedConeTriangle (genUnit Λ' i j) ⋙ D(Mod.comap (coefficientMap a S)).mapTriangle ⟶
      D(Mod.comap (coefficientMap a T)) ⋙ derivedConeTriangle (genUnit Λ i j) :=
  derivedConeTriangleExchangeWithUnit (genUnit Λ' i j) (genUnit Λ i j)
    (Mod.comap (coefficientMap a T)) (Mod.comap (coefficientMap a S))
    (comapUpperStarIso a i).hom (restrictionSpecializationSnd a i j)
    (unitExchange_comm _ _ _ _)
    (Mod.comap (coefficientMap a T)).mapDerivedCategoryFactors
    (Mod.comap (coefficientMap a S)).mapDerivedCategoryFactors

/-- The second vertex of the derived restriction exchange pastes the commutations with
special pullback, generic pushforward and generic pullback. -/
abbrev derivedRestrictionSpecializationSnd :=
  whiskerLeft (L((j)^*⟦Λ'⟧) ⋙ R((j)_*⟦Λ'⟧)) (restrictionUpperStarIso a i).hom ≫
    whiskerRight (whiskerLeft L((j)^*⟦Λ'⟧) (derivedLowerStarRestrictionIso a j).hom ≫
      whiskerRight (restrictionUpperStarIso a j).hom R((j)_*⟦Λ⟧)) L((i)^*⟦Λ⟧)

set_option maxHeartbeats 1000000 in
/-- The mate in the second component is `comapLowerStarIso`. -/
theorem restrictionSpecializationSnd_eq : restrictionSpecializationSnd a i j =
    whiskerLeft ((j)^*⟦Λ'⟧ ⋙ (j)_*⟦Λ'⟧) (comapUpperStarIso a i).hom ≫
      whiskerRight (whiskerLeft (j)^*⟦Λ'⟧ (comapLowerStarIso a j).hom ≫
        whiskerRight (comapUpperStarIso a j).hom (j)_*⟦Λ⟧) (i)^*⟦Λ⟧ := by
  have hm : mateEquiv (upperStarLowerStarAdjunction Λ' j) (upperStarLowerStarAdjunction Λ j)
      (comapUpperStarIso a j).inv = (comapLowerStarIso a j).hom :=
    (Adjunction.isMateSquare_iff _ _ _ _).1 (isMateSquare_comapUpperStarIso_comapLowerStarIso a j)
  unfold restrictionSpecializationSnd unitExchangeSnd
  simp only [Iso.symm_hom, Iso.symm_inv, hm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- Restriction of scalars on the nearby complex is computed by the degreewise restriction
square through the computation maps for the push-pull composite. -/
theorem computesExchange_derivedRestrictionSpecializationSnd :
    ComputesExchange (restrictionSpecializationSnd a i j) (derivedRestrictionSpecializationSnd a i j)
      (Mod.comap (coefficientMap a T)).mapDerivedCategoryFactors
      (Mod.comap (coefficientMap a S)).mapDerivedCategoryFactors
      (nearbyUnitOnComplexes (asIso ((i)^*⟦Λ'⟧).leftDerivedFunctorCounit)
        (asIso ((j)^*⟦Λ'⟧).leftDerivedFunctorCounit))
      (nearbyUnitOnComplexes (asIso ((i)^*⟦Λ⟧).leftDerivedFunctorCounit)
        (asIso ((j)^*⟦Λ⟧).leftDerivedFunctorCounit)) := by
  have hi := computesExchange_of_fstRealization _ _ _ _ _ _
    (fstRealization_restrictionUpperStarIso a i)
  have hj := computesExchange_of_fstRealization _ _ _ _ _ _
    (fstRealization_restrictionUpperStarIso a j)
  have hr : ComputesExchange (comapLowerStarIso a j).hom (derivedLowerStarRestrictionIso a j).hom
      (Mod.comap (coefficientMap a G)).mapDerivedCategoryFactors
      (Mod.comap (coefficientMap a T)).mapDerivedCategoryFactors
      (rightDerivedUnitOnComplexes (j)_*⟦Λ'⟧) (rightDerivedUnitOnComplexes (j)_*⟦Λ⟧) :=
    derivedLowerStarRestrictionIso_hom_app_Q a j
  have hp := computesExchange_paste (computesExchange_paste hj hr) hi
  rw [restrictionSpecializationSnd_eq, nearbyUnitOnComplexes_eq_paste, nearbyUnitOnComplexes_eq_paste]
  exact hp

/-- The first vertex of the restriction exchange is the pullback comparison. -/
theorem specializationConeRestriction_hom₁
    (K : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology T) Ab.{u + 1}) (condensedRingObj Λ' T))) :
    D(Mod.comap (coefficientMap a S)).map
        ((unitConeπ₁Iso (upperStarLowerStarAdjunction Λ' j)
          (asIso ((i)^*⟦Λ'⟧).leftDerivedFunctorCounit)).inv.app K) ≫
        ((specializationConeRestriction a i j).app K).hom₁ ≫
        (unitConeπ₁Iso (upperStarLowerStarAdjunction Λ j)
          (asIso ((i)^*⟦Λ⟧).leftDerivedFunctorCounit)).hom.app
            (D(Mod.comap (coefficientMap a T)).obj K) =
      (restrictionUpperStarIso a i).hom.app K :=
  unitConeExchangeWithUnit_hom₁ (upperStarLowerStarAdjunction Λ' j) (upperStarLowerStarAdjunction Λ j)
    (comapUpperStarIso a i).hom (restrictionSpecializationSnd a i j) (unitExchange_comm _ _ _ _)
    (Mod.comap (coefficientMap a T)).mapDerivedCategoryFactors
    (Mod.comap (coefficientMap a S)).mapDerivedCategoryFactors _ _ _
    (fstRealization_restrictionUpperStarIso a i) K

variable [WeaklyEtale j]

/-- The second vertex of the restriction exchange is the pasting of the three derived
commutation maps. The weakly étale hypothesis identifies the second vertices with nearby
cycles. -/
theorem specializationConeRestriction_hom₂
    (K : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology T) Ab.{u + 1}) (condensedRingObj Λ' T))) :
    D(Mod.comap (coefficientMap a S)).map
        ((unitConeπ₂Iso (upperStarLowerStarAdjunction Λ' j)
          (asIso ((i)^*⟦Λ'⟧).leftDerivedFunctorCounit)
          (asIso ((j)^*⟦Λ'⟧).leftDerivedFunctorCounit)).inv.app K) ≫
        ((specializationConeRestriction a i j).app K).hom₂ ≫
        (unitConeπ₂Iso (upperStarLowerStarAdjunction Λ j)
          (asIso ((i)^*⟦Λ⟧).leftDerivedFunctorCounit)
          (asIso ((j)^*⟦Λ⟧).leftDerivedFunctorCounit)).hom.app
            (D(Mod.comap (coefficientMap a T)).obj K) =
      (derivedRestrictionSpecializationSnd a i j).app K :=
  unitConeExchangeWithUnit_hom₂ (upperStarLowerStarAdjunction Λ' j) (upperStarLowerStarAdjunction Λ j)
    (comapUpperStarIso a i).hom (restrictionSpecializationSnd a i j) (unitExchange_comm _ _ _ _)
    (Mod.comap (coefficientMap a T)).mapDerivedCategoryFactors
    (Mod.comap (coefficientMap a S)).mapDerivedCategoryFactors _ _ _ _ _
    (computesExchange_derivedRestrictionSpecializationSnd a i j) K

private theorem isIso_of_identifications {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {X Y : C} {P Q : D} (e : X ≅ Y) (d : P ≅ Q) (m : F.obj X ⟶ P) (n : F.obj Y ⟶ Q)
    (h : F.map e.inv ≫ m ≫ d.hom = n) (hn : IsIso n) : IsIso m := by
  have : IsIso (F.map e.inv) := Iso.isIso_hom (F.mapIso e.symm)
  have : IsIso d.hom := Iso.isIso_hom d
  exact (isIso_comp_right_iff _ _).1 ((isIso_comp_left_iff _ _).1 ((congrArg IsIso h).mpr hn))

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
/-- The exchange of unit cone triangles along restriction of scalars is invertible when
the generic projection is weakly étale. -/
theorem isIso_specializationConeRestriction :
    IsIso (specializationConeRestriction a i j) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro K
  let e := specializationConeRestriction a i j
  have h₁ : IsIso (e.app K).hom₁ :=
    isIso_of_identifications D(Mod.comap (coefficientMap a S))
      ((unitConeπ₁Iso (upperStarLowerStarAdjunction Λ' j)
        (asIso ((i)^*⟦Λ'⟧).leftDerivedFunctorCounit)).app K)
      ((unitConeπ₁Iso (upperStarLowerStarAdjunction Λ j)
        (asIso ((i)^*⟦Λ⟧).leftDerivedFunctorCounit)).app
          (D(Mod.comap (coefficientMap a T)).obj K))
      _ _ (specializationConeRestriction_hom₁ a i j K)
      (Iso.isIso_hom ((restrictionUpperStarIso a i).app K))
  have h₂ : IsIso (e.app K).hom₂ := by
    let c := (restrictionUpperStarIso a i).app
      (R((j)_*⟦Λ'⟧).obj (L((j)^*⟦Λ'⟧).obj K))
    let d := (derivedLowerStarRestrictionIso a j).app (L((j)^*⟦Λ'⟧).obj K) ≪≫
      R((j)_*⟦Λ⟧).mapIso ((restrictionUpperStarIso a j).app K)
    have h := Iso.isIso_hom (c ≪≫ L((i)^*⟦Λ⟧).mapIso d)
    exact isIso_of_identifications D(Mod.comap (coefficientMap a S))
      ((unitConeπ₂Iso (upperStarLowerStarAdjunction Λ' j)
        (asIso ((i)^*⟦Λ'⟧).leftDerivedFunctorCounit)
        (asIso ((j)^*⟦Λ'⟧).leftDerivedFunctorCounit)).app K)
      ((unitConeπ₂Iso (upperStarLowerStarAdjunction Λ j)
        (asIso ((i)^*⟦Λ⟧).leftDerivedFunctorCounit)
        (asIso ((j)^*⟦Λ⟧).leftDerivedFunctorCounit)).app
          (D(Mod.comap (coefficientMap a T)).obj K))
      _ _ (specializationConeRestriction_hom₂ a i j K) h
  have h₃ := isIso₃_of_isIso₁₂ (e.app K)
    (D(Mod.comap (coefficientMap a S)).map_distinguished _
      (derivedConeTriangle_distinguished (genUnit Λ' i j) K))
    (derivedConeTriangle_distinguished (genUnit Λ i j) _) h₁ h₂
  exact Triangle.isIso_of_isIsos (e.app K) h₁ h₂ h₃

/-- The natural restriction-of-scalars isomorphism of specialization cone triangles. -/
def specializationConeRestrictionIso :
    derivedConeTriangle (genUnit Λ' i j) ⋙ D(Mod.comap (coefficientMap a S)).mapTriangle ≅
      D(Mod.comap (coefficientMap a T)) ⋙ derivedConeTriangle (genUnit Λ i j) :=
  have := isIso_specializationConeRestriction a i j
  asIso (specializationConeRestriction a i j)

end Cones

end Langlands.Henniart.Laumon
