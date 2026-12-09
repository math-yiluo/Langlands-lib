import Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
import Langlands.Geometry.EtaleCoefficientUniverseLift
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.ProjectionFormulaExtendScalars

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.LambdaAdicRealization

open EtaleDerivedSections EtaleFrobeniusCorrespondenceLefschetz EtaleInverseImage

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 K : Type u} [CommRing 𝒪] [Field K] [Algebra 𝒪 K]

/-- The integral and rational parts of a coefficient embedding, presented at its
finite image in the package's algebraic closure of `ℚ_[ℓ]`. -/
structure CoefficientPresentation (ℓ : ℕ) [Fact ℓ.Prime] (𝒪 K : Type u)
    [CommRing 𝒪] [Field K] [Algebra 𝒪 K] where
  stage : PadicAlgCl.FiniteIntermediateField ℓ
  integerEquiv : 𝒪 ≃+* PadicAlgCl.integers ℓ stage.1
  fieldEquiv : K ≃+* stage.1
  commutes : fieldEquiv.toRingHom.comp (algebraMap 𝒪 K) =
    (PadicAlgCl.integers ℓ stage.1).subtype.comp integerEquiv.toRingHom

variable (P : CoefficientPresentation ℓ 𝒪 K)

/-- The scalar embedding used for rational comparison. -/
noncomputable def CoefficientPresentation.embedding : K →+* PadicAlgCl ℓ :=
  P.stage.1.subtype.comp P.fieldEquiv.toRingHom

/-- The actual map from integral coefficients to the package's rational coefficients. -/
noncomputable abbrev CoefficientPresentation.condensedMap :
    Profinite.integersRingObj.{u} ℓ P.stage ⟶ Profinite.padicAlgClRingObj ℓ :=
  Profinite.integersRingObjToSubfieldRingObj ℓ P.stage ≫
    Profinite.subfieldRingObjToPadicAlgClRingObj ℓ P.stage

/-- The integral coefficient ring on the small pro-étale site. -/
noncomputable abbrev integralRing (X : Scheme.{u}) :=
  ProEtale.condensedRingObj (Profinite.integersRingObj.{u} ℓ P.stage) X

/-- The integral-to-rational coefficient change on the small pro-étale site. -/
noncomputable abbrev rationalizationMap (X : Scheme.{u}) :=
  ProEtale.coefficientMap P.condensedMap X

/-
The multiplicativity argument is adapted from `FiniteComparison.lean` in Weil Conjectures,
commit a25955cde4f85f67bef3149a6efc3efe20c22132, under the Apache 2.0 license.
Copyright (c) 2026 Claude. All rights reserved.
Modified in the Library to apply to an arbitrary small topological ring.
-/
/-- The canonical map from discrete to condensed coefficients is multiplicative for any
small topological ring. Its construction only uses the two constant-sheaf comparisons
and the morphism from constant to continuous functions. -/
private theorem constToCondensed_isMonHom (X : Scheme.{u}) (T : Type)
    [TopologicalSpace T] [Ring T] [IsTopologicalRing T] :
    IsMonHom (ProEtale.constRingSheafToCondensedRingObj X T) := by
  open ProEtale in
  let R := AddCommGrpCat.of (ULift.{u + 1} T)
  let cX := constantSheaf (Scheme.ProEt.topology X) Ab.{u + 1}
  let cS := constantSheaf (Scheme.ProEt.topology ProEtale.specZ.{u}) Ab.{u + 1}
  let cP := constantSheaf (coherentTopology Profinite.{u}) Ab.{u + 1}
  let π := (ProEtale.toSpecZ X)^*[Ab.{u + 1}]
  have hA : @IsMonHom _ _ _ _ _ (cX.monObjObj R) (π.monObjObj (cS.obj R))
      ((ProEtale.constantSheafToUpperStarToSpecZ X).app R) :=
    IsMonHom.of_eq _ rfl (Functor.monObjObj_comp cS π R)
      (hf := NatTrans.isMonHom_app (ProEtale.constantSheafToUpperStarToSpecZ X) R)
  have hB : @IsMonHom _ _ _ _ _ (cS.monObjObj R)
      (ProEtale.pointUpperStar.monObjObj (cP.obj R))
      (ProEtale.constantSheafToPointUpperStar.app R) :=
    IsMonHom.of_eq _ rfl (Functor.monObjObj_comp cP ProEtale.pointUpperStar R)
      (hf := NatTrans.isMonHom_app ProEtale.constantSheafToPointUpperStar R)
  have hκ : @IsMonHom _ _ _ _ _ (cP.monObjObj R) _
      (Profinite.constRingSheafToContinuousMapRingObj T) :=
    IsMonHom.of_eq _ (Functor.monObjObj_comp (Functor.const _) (presheafToSheaf _ _) R).symm rfl
  have hD : @IsMonHom _ _ _ _ _
      (π.monObjObj (ProEtale.pointUpperStar.obj (cP.obj R))) _
      ((ProEtale.upperStarFromPoint X).map (Profinite.constRingSheafToContinuousMapRingObj T)) :=
    IsMonHom.of_eq _ (Functor.monObjObj_comp ProEtale.pointUpperStar π (cP.obj R)) rfl
  have hC : @IsMonHom _ _ _ _ _ (π.monObjObj (cS.obj R))
      (π.monObjObj (ProEtale.pointUpperStar.obj (cP.obj R)))
      (π.map (ProEtale.constantSheafToPointUpperStar.app R)) :=
    @Functor.map.instIsMonHom _ _ _ _ _ _ π _ _ _ _ _ _ hB
  have : @IsMonHom _ _ _ _ _ (cX.monObjObj R) _ (ProEtale.constRingSheafToCondensedRingObj X T) :=
    @instIsMonHomComp _ _ _ _ _ _ (cX.monObjObj R) (π.monObjObj (cS.obj R))
      ((ProEtale.upperStarFromPoint X).monObjObj _) _ _ hA
      (@instIsMonHomComp _ _ _ _ _ _ (π.monObjObj (cS.obj R))
        (π.monObjObj (ProEtale.pointUpperStar.obj (cP.obj R)))
        ((ProEtale.upperStarFromPoint X).monObjObj _) _ _ hC hD)
  exact IsMonHom.of_eq (h₁ := cX.monObjObj R) _
    (Functor.monObjObj_comp (Functor.const _) (presheafToSheaf _ _) R) rfl

/-- The constant ring sheaf on the integral stage, using the discrete ring. -/
noncomputable abbrev discreteRing (X : Scheme.{u}) :=
  Sheaf.constRingSheaf (Scheme.ProEt.topology X)
    (ULift.{u + 1} (PadicAlgCl.integers ℓ P.stage.1))

/-- The map from the constant ring sheaf to the topological integral coefficients. -/
noncomputable abbrev discreteToIntegral (X : Scheme.{u}) : discreteRing P X ⟶ integralRing P X :=
  letI := PadicAlgCl.normedFieldOfAlgebra ℓ P.stage.1
  ProEtale.constRingSheafToCondensedRingObj X (PadicAlgCl.integers ℓ P.stage.1)

instance (X : Scheme.{u}) : IsMonHom (discreteToIntegral P X) :=
  letI := PadicAlgCl.normedFieldOfAlgebra ℓ P.stage.1
  constToCondensed_isMonHom X _

/-- Étale sheaves pulled back along `ν`, with the discrete integral stage as coefficients. -/
noncomputable def discreteLevel (X : Scheme.{u}) : ModuleSheaf X 𝒪 ⥤
    Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (discreteRing P X) :=
  let e := (ULift.ringEquiv.trans P.integerEquiv.symm).trans ULift.ringEquiv.symm
  EtaleCoefficientUniverseLift.sheafLift 𝒪 X ⋙
    ProEtale.comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1} 𝒪)) X ⋙
    sheafCompose _ (ModuleCat.restrictScalars e.toRingHom) ⋙
    (Sheaf.modConstRingSheafEquivalence _ _).inverse

/-- Finite levels as modules over the integral condensed coefficients. -/
noncomputable def integralLevel (X : Scheme.{u}) : ModuleSheaf X 𝒪 ⥤
    Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (integralRing P X) :=
  discreteLevel P X ⋙ Mod.extendScalars (discreteToIntegral P X)

/-- The canonical comparison after restriction to the discrete coefficient ring. -/
noncomputable def levelUnit (X : Scheme.{u}) :
    discreteLevel P X ⟶ integralLevel P X ⋙ Mod.comap (discreteToIntegral P X) where
  app M := (Mod.extendRestrictAdjunction (discreteToIntegral P X)).unit.app
    ((discreteLevel P X).obj M)
  naturality _ _ f := (Mod.extendRestrictAdjunction (discreteToIntegral P X)).unit.naturality
    ((discreteLevel P X).map f)

/-- The inverse limit of the pulled-back integral levels, functorial in the tower. -/
noncomputable def integralLimit (X : Scheme.{u}) : (ℕᵒᵖ ⥤ ModuleSheaf X 𝒪) ⥤
    Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (integralRing P X) :=
  (Functor.whiskeringRight _ _ _).obj (integralLevel P X) ⋙ lim

/-- The package's rational coefficient ring on the small pro-étale site. -/
noncomputable abbrev rationalRing (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u}) :=
  ProEtale.condensedRingObj (Profinite.padicAlgClRingObj ℓ) X

-- Use the same small-hom localization as the package's bounded constructible category.
noncomputable local instance (priority := 30000) adicDerived {X : Scheme.{u}}
    (R : Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) [MonObj R] [IsCommMonObj R] :
    HasDerivedCategory.{u + 1} (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) R) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1, u + 1, u + 2} _

/-- Place the integral adic limit in degree zero and extend scalars in the derived category. -/
noncomputable def ambientRealization (X : Scheme.{u}) : (ℕᵒᵖ ⥤ ModuleSheaf X 𝒪) ⥤
    DerivedCategory.{u + 1} (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (rationalRing ℓ X)) :=
  integralLimit P X ⋙ DerivedCategory.singleFunctor _ 0 ⋙
    (Mod.extendScalars (rationalizationMap P X)).leftDerivedFunctor

/-- Lisse reduction systems with their actual natural transformations. -/
abbrev LisseSystems (𝒪 : Type u) [CommRing 𝒪] [IsLocalRing 𝒪] (X : Scheme.{u}) :=
  ObjectProperty.FullSubcategory (IsLisseReductionSystem (𝒪 := 𝒪) (X₀ := X))

/-- The bounded constructible category with the package's algebraically closed coefficients. -/
noncomputable abbrev Realized (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u}) :=
  ProEtale.BoundedConstructible (rationalRing ℓ X)

/-- The bounded constructible realization induced by the ambient functor. -/
noncomputable def realizationFunctor [IsLocalRing 𝒪] (X : Scheme.{u})
    (h : ∀ S : LisseSystems 𝒪 X,
      ProEtale.boundedConstructible (rationalRing ℓ X) ((ambientRealization P X).obj S.obj)) :
    LisseSystems 𝒪 X ⥤ Realized ℓ X :=
  ObjectProperty.lift (ProEtale.boundedConstructible (rationalRing ℓ X))
    (ObjectProperty.ι (IsLisseReductionSystem (𝒪 := 𝒪) (X₀ := X)) ⋙ ambientRealization P X) h

/-- The functor with object `lambdaSpace K D` and maps induced by `limMap` and base change. -/
noncomputable def lambdaModules (K : Type u) [Field K] [Algebra 𝒪 K] :
    (ℕᵒᵖ ⥤ ModuleCat.{u} 𝒪) ⥤ ModuleCat.{u} K where
  obj D := ModuleCat.of K (lambdaSpace K D)
  map f := ModuleCat.ofHom ((limMap f).hom.baseChange K)
  map_id D := by
    have e : limMap (𝟙 D) = 𝟙 (limit D) :=
      (lim : (ℕᵒᵖ ⥤ ModuleCat.{u} 𝒪) ⥤ _).map_id D
    rw [e, ModuleCat.hom_id, LinearMap.baseChange_id, ModuleCat.ofHom_id]
  map_comp f g := by
    have e : limMap (f ≫ g) = limMap f ≫ limMap g :=
      (lim : (ℕᵒᵖ ⥤ ModuleCat.{u} 𝒪) ⥤ _).map_comp f g
    rw [e, ModuleCat.hom_comp, LinearMap.baseChange_comp, ModuleCat.ofHom_comp]

/-- The inverse limit, localized at `K` and then tensored along the coefficient embedding. -/
noncomputable def extendedLambdaModules : (ℕᵒᵖ ⥤ ModuleCat.{u} 𝒪) ⥤
    ModuleCat.{u + 1} (PadicAlgCl ℓ) :=
  lambdaModules K ⋙ ModuleCat.extendScalars P.embedding ⋙ ModuleCat.uliftFunctor.{u + 1, u, 0} (PadicAlgCl ℓ)

/-- An object of the separated finite-type category over a field. -/
structure SeparatedFiniteType (Ω : Type u) [Field Ω] where
  base : Over (Spec (.of Ω))
  [locallyOfFiniteType : LocallyOfFiniteType base.hom]
  [quasiCompact : QuasiCompact base.hom]
  [isSeparated : IsSeparated base.hom]

attribute [instance] SeparatedFiniteType.locallyOfFiniteType SeparatedFiniteType.quasiCompact
  SeparatedFiniteType.isSeparated

/-- Bundle the hypotheses on a geometric scheme already given in the over category. -/
def SeparatedFiniteType.of {Ω : Type u} [Field Ω] (X : Over (Spec (.of Ω)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] :
    SeparatedFiniteType Ω where
  base := X

/-- Pullback of lisse systems along the Library's inverse image functor. -/
noncomputable def systemPullback [IsLocalRing 𝒪] {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h : ∀ S : LisseSystems 𝒪 Y, IsLisseReductionSystem (S.obj ⋙ inverseImage f 𝒪)) :
    LisseSystems 𝒪 Y ⥤ LisseSystems 𝒪 X :=
  ObjectProperty.lift (IsLisseReductionSystem (𝒪 := 𝒪) (X₀ := X))
    (ObjectProperty.ι _ ⋙ (Functor.whiskeringRight _ _ _).obj (inverseImage f 𝒪)) h

end Langlands.Geometry.LambdaAdicRealization
