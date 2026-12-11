import Langlands.Geometry.LambdaAdicWeilSheafInputs
import Langlands.Geometry.EtaleInverseImageTrivialFactors

/-!
# The stalk operator of Weil sheaf data as a derived stalk of the Weil structure

For Weil sheaf data `W : WeilSheafData X₀ D L`, a lift `Fj` of the `j`-th Frobenius power
(`j > 0`) and a geometric point `y` of the geometric fibre `X̄` fixed by `Fj`, this module
computes the stalk operator `W.stalkOperator j Fj hFj y` (the Library's local operator at `y`,
extended to `ℚ̄_ℓ` and carried by `D.stalkIso` and `W.iso`).

## Main results

- `stalkIso_inv_comp_localOperator_comp_stalkIso_hom`: at a point `x` fixed by `f`, the local
  operator of `φ : f^* S ⟶ S` carried by `D.stalkIso` is the derived stalk at `x` of
  `D.realization.pullbackCoefficient f φ`, after the identification of the derived stalks at `x`
  and `x ≫ f` and `proEtaleStalkComp` (from `D.stalkPullback` and the naturality of
  `D.stalkIso`).
- `WeilSheafData.stalkOperator_eq`: with the field `W.frobenius` (its hypothesis `hFr` given by
  `fibreFrobeniusLift_left_eq`), the stalk operator is the identification of the derived stalks
  of the derived carrier at `y` and `y ≫ Fj`, followed by `proEtaleStalkComp` and the derived
  stalk at `y` of `derivedFrobeniusIso`.
- `leftDerivedUpperStarSingleIso`: the derived pullback of a module object placed in degree zero
  is its pullback placed in degree zero, with its compatibilities with the composition
  isomorphisms, transports along equal morphisms and morphisms in degree zero.
- `proEtaleStalk_derivedFrobeniusIso`: the derived stalk at `y` of `derivedFrobeniusIso` (after
  the two identifications above) is the degree zero graded piece of the endomorphism
  `Ψ : y^* M = (y ≫ Fj)^* M ≅ y^* Fj^* M ⟶ y^* Fr^ʲ^* M ⟶ y^* M` of the condensed carrier `M`
  placed in degree zero, the last two maps being `y^*` of `fibreFrobeniusPullbackIso` and of
  `condensedFrobeniusPowIso`.
- `WeilSheafData.stalkOperator_eq_gradedHom_map`: the stalk operator is that graded piece.

## Implementation notes

`adicStalkDerivedCategory` is the derived category of module objects used by the package's
bounded constructible category; it is a local instance of priority 30000 here and in the modules
importing this one, so that their statements share one instance. The geometric point `y` of
`proEtaleStalk_derivedFrobeniusIso` has source `Spec k̄` with the ring structure
`Field.toCommRing`, the form of the points of the geometric fibre (`fixedPoints`); the instance
`AlgebraicClosure.instCommRing` found by default gives a definitionally equal object on which the
kernel's comparisons are much slower.
-/

noncomputable section

namespace Langlands.Geometry.LambdaAdicWeilSheaf

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open _root_.AlgebraicGeometry.ProEtale _root_.AlgebraicGeometry.ProEtale.CondensedRing
open EtaleDerivedSections EtaleDerivedGlobalPullback EtaleInverseImage
open EtaleFrobeniusCorrespondenceLefschetz LambdaAdicRealization EtaleSmoothProperPurity
open Langlands.Shimura.Coefficients Langlands.Cohomology.Weights
open scoped CategoryTheory.Obj

universe u wX wY wR

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

attribute [-instance] ModuleObjectRingedComparison.coefficientMonoid
attribute [-instance] WeilConjectures.SixFunctors.integralModel_coefficientMonObj

/-- The derived category of module objects on the pro-étale site as the localization used by the
package's bounded constructible category. -/
noncomputable abbrev adicStalkDerivedCategory {X : Scheme.{u}}
    (R : Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) [MonObj R] [IsCommMonObj R] :
    HasDerivedCategory.{u + 1}
      (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) R) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1, u + 1, u + 2} _

attribute [local instance 30000] adicStalkDerivedCategory

section Etale

variable {𝒪 : Type u} [CommRing 𝒪]

/-- The sheaf-level form of the local operator for the identity correspondence. -/
theorem localOperator_id_app_aux {X Y : Scheme.{u}} (F : X ⟶ X) (x₁ x : Y ⟶ X) (e : x₁ = x)
    (hy : x₁ = x₁ ≫ F) (h : x = x ≫ F)
    {G G' : Sheaf X.smallEtaleTopology (ModuleCat.{u} 𝒪)} (φ : (inverseImage F 𝒪).obj G ⟶ G') :
    (inverseImageCongr 𝒪 e).inv.app G ≫ (inverseImageCongr 𝒪 hy).hom.app G ≫
        (inverseImageComp 𝒪 F x₁).inv.app G ≫ (inverseImage x₁ 𝒪).map φ ≫
        (inverseImageCongr 𝒪 e).hom.app G' =
      (inverseImageCongr 𝒪 h).hom.app G ≫ (inverseImageComp 𝒪 F x).inv.app G ≫
        (inverseImage x 𝒪).map φ := by
  subst e
  simp only [inverseImageCongr_refl, Iso.refl_inv, Iso.refl_hom, NatTrans.id_app,
    Category.id_comp, Category.comp_id]

/-- The local operator of `φ` for the identity correspondence at a point `x` fixed by `F`, read on
the stalk diagram `S ⋙ (x^* ⋙ Γ)`: the identification `x^* = (x ≫ F)^*`, the composition
isomorphism `(x ≫ F)^* ≅ F^* ⋙ x^*` and the stalk of `φ`. -/
theorem localOperator_id_eq {X : Scheme.{u}} {Ω' : Type u} [Field Ω'] (F : X ⟶ X)
    (S : ℕᵒᵖ ⥤ Sheaf X.smallEtaleTopology (ModuleCat.{u} 𝒪))
    (φ : S ⋙ inverseImage F 𝒪 ⟶ S) (x : Spec (.of Ω') ⟶ X) (hx : x ≫ 𝟙 X = (x ≫ 𝟙 X) ≫ F)
    (h : x = x ≫ F) :
    (Functor.isoWhiskerRight (Functor.isoWhiskerLeft S (inverseImageId 𝒪 X) ≪≫
        Functor.rightUnitor S) (inverseImage x 𝒪 ⋙ sections (Spec (.of Ω')) 𝒪)).inv ≫
      localOperator φ (𝟙 _) x hx ≫
      (Functor.isoWhiskerRight (Functor.isoWhiskerLeft S (inverseImageId 𝒪 X) ≪≫
        Functor.rightUnitor S) (inverseImage x 𝒪 ⋙ sections (Spec (.of Ω')) 𝒪)).hom =
    Functor.whiskerLeft S (Functor.whiskerRight (inverseImageCongr 𝒪 h).hom
        (sections (Spec (.of Ω')) 𝒪)) ≫
      Functor.whiskerLeft S (Functor.whiskerRight (inverseImageComp 𝒪 F x).inv
        (sections (Spec (.of Ω')) 𝒪)) ≫
      Functor.whiskerRight φ (inverseImage x 𝒪 ⋙ sections (Spec (.of Ω')) 𝒪) := by
  ext n : 2
  simp only [localOperator, inverseImageSquare, projectionInverseImageIso, NatTrans.comp_app,
    Functor.isoWhiskerRight_inv, Functor.isoWhiskerRight_hom, Iso.trans_inv, Iso.trans_hom,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.isoWhiskerLeft_inv,
    Functor.isoWhiskerLeft_hom, Functor.rightUnitor_inv_app, Functor.rightUnitor_hom_app,
    Iso.symm_hom, NatTrans.id_app, Functor.comp_obj, Functor.comp_map, Category.id_comp,
    Category.comp_id, CategoryTheory.Functor.map_id, Functor.map_comp, Category.assoc]
  have h1 := inverseImageComp_id_target_app 𝒪 x (S.obj n)
  have h2 : (inverseImageComp 𝒪 (𝟙 X) x).inv.app (S.obj n) =
      (inverseImageCongr 𝒪 (Category.comp_id x)).hom.app (S.obj n) ≫
        (inverseImage x 𝒪).map ((inverseImageId 𝒪 X).inv.app (S.obj n)) := by
    rw [← cancel_epi ((inverseImageComp 𝒪 (𝟙 X) x).hom.app (S.obj n)), Iso.hom_inv_id_app, h1,
      Category.assoc, Iso.inv_hom_id_app_assoc, ← Functor.map_comp, Iso.hom_inv_id_app,
      CategoryTheory.Functor.map_id]
    rfl
  have key := localOperator_id_app_aux F (x ≫ 𝟙 X) x (Category.comp_id x) hx h (φ.app n)
  rw [h1, h2]
  simp only [← Functor.map_comp, Category.assoc, Iso.inv_hom_id_app_assoc,
    CategoryTheory.Functor.map_id, Category.comp_id]
  rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  rw [key]

end Etale

section Derived

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- The derived pullback of a module object placed in degree zero is its pullback placed in
degree zero: `Lf^* ≅ D(f^*)` (`leftDerivedUpperStarIsoMapDerivedCategory`) and
`D(f^*)(N[0]) ≅ (f^* N)[0]` (`Functor.mapDerivedCategorySingleFunctor`). -/
def leftDerivedUpperStarSingleIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    (N : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y)) :
    (f)^*⟦Λ⟧.leftDerivedFunctor.obj ((DerivedCategory.singleFunctor _ 0).obj N) ≅
      (DerivedCategory.singleFunctor _ 0).obj ((f)^*⟦Λ⟧.obj N) :=
  (CondensedRing.leftDerivedUpperStarIsoMapDerivedCategory Λ f).app _ ≪≫
    ((f)^*⟦Λ⟧.mapDerivedCategorySingleFunctor 0).app N

/-- The composition isomorphism of derived pullbacks, on a module object placed in degree zero,
is the composition isomorphism of the pullbacks placed in degree zero. -/
theorem leftDerivedUpperStarComp_hom_app_single {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (M : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1}) (condensedRingObj Λ Z)) :
    (CondensedRing.leftDerivedUpperStarComp Λ f g).hom.app ((DerivedCategory.singleFunctor _ 0).obj
        M) ≫
        (f)^*⟦Λ⟧.leftDerivedFunctor.map (leftDerivedUpperStarSingleIso Λ g M).hom ≫
        (leftDerivedUpperStarSingleIso Λ f ((g)^*⟦Λ⟧.obj M)).hom =
      (leftDerivedUpperStarSingleIso Λ (f ≫ g) M).hom ≫
        (DerivedCategory.singleFunctor _ 0).map ((upperStarComp Λ f g).hom.app M) := by
  have h := Functor.mapDerivedCategoryNatIso_comp_hom_app_singleFunctor (g)^*⟦Λ⟧ (f)^*⟦Λ⟧
    (f ≫ g)^*⟦Λ⟧ (upperStarComp Λ f g) M
  simp only [leftDerivedUpperStarSingleIso, CondensedRing.leftDerivedUpperStarComp,
    CondensedRing.leftDerivedUpperStarIsoMapDerivedCategory, Functor.leftDerivedFunctorNatIso,
    Functor.leftDerivedFunctorCompIso, Iso.trans_hom, Iso.app_hom, NatTrans.comp_app,
    Iso.symm_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Category.assoc, Iso.inv_hom_id_app_assoc,
    Functor.map_comp]
  congr 1
  have hn := NatIso.naturality_1 ((f)^*⟦Λ⟧.leftDerivedFunctorIsoMapDerivedCategory)
    ((g)^*⟦Λ⟧.leftDerivedFunctorIsoMapDerivedCategory.hom.app
        ((DerivedCategory.singleFunctor _ 0).obj M) ≫
      ((g)^*⟦Λ⟧.mapDerivedCategorySingleFunctor 0).hom.app M)
  rw [← Functor.map_comp_assoc ((f)^*⟦Λ⟧.leftDerivedFunctor), reassoc_of% hn,
    ← Functor.map_comp_assoc, Iso.inv_hom_id_app_assoc, ← h]

/-- The derived pullbacks of a module object in degree zero along equal morphisms are identified
compatibly with `leftDerivedUpperStarSingleIso`. -/
theorem eqToHom_comp_leftDerivedUpperStarSingleIso_hom {X Y : Scheme.{u}} {f f' : X ⟶ Y}
    (h : f = f')
    (N : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y)) :
    eqToHom (congrArg (fun z ↦ (z)^*⟦Λ⟧.leftDerivedFunctor.obj
        ((DerivedCategory.singleFunctor _ 0).obj N)) h) ≫
        (leftDerivedUpperStarSingleIso Λ f' N).hom =
      (leftDerivedUpperStarSingleIso Λ f N).hom ≫
        (DerivedCategory.singleFunctor _ 0).map (eqToHom (congrArg (fun z ↦ (z)^*⟦Λ⟧.obj N) h)) :=
            by
  subst h
  simp only [eqToHom_refl, Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]

/-- `leftDerivedUpperStarSingleIso` is natural in the module object. -/
theorem leftDerivedUpperStarSingleIso_hom_naturality {X Y : Scheme.{u}} (f : X ⟶ Y)
    {N N' : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y)}
    (g : N ⟶ N') :
    (f)^*⟦Λ⟧.leftDerivedFunctor.map ((DerivedCategory.singleFunctor _ 0).map g) ≫
        (leftDerivedUpperStarSingleIso Λ f N').hom =
      (leftDerivedUpperStarSingleIso Λ f N).hom ≫
        (DerivedCategory.singleFunctor _ 0).map ((f)^*⟦Λ⟧.map g) := by
  have h1 := (CondensedRing.leftDerivedUpperStarIsoMapDerivedCategory Λ f).hom.naturality
    ((DerivedCategory.singleFunctor _ 0).map g)
  have h2 := ((f)^*⟦Λ⟧.mapDerivedCategorySingleFunctor 0).hom.naturality g
  simp only [Functor.comp_map] at h2
  simp only [leftDerivedUpperStarSingleIso, Iso.trans_hom, Iso.app_hom, Category.assoc]
  rw [reassoc_of% h1, h2]

/-- The derived pullback of a morphism of module objects in degree zero is the pullback of the
morphism in degree zero, conjugated by `leftDerivedUpperStarSingleIso`. -/
theorem leftDerivedFunctor_map_singleFunctor_map {X Y : Scheme.{u}} (f : X ⟶ Y)
    {N N' : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y)}
    (g : N ⟶ N') :
    (f)^*⟦Λ⟧.leftDerivedFunctor.map ((DerivedCategory.singleFunctor _ 0).map g) =
      (leftDerivedUpperStarSingleIso Λ f N).hom ≫
        (DerivedCategory.singleFunctor _ 0).map ((f)^*⟦Λ⟧.map g) ≫
        (leftDerivedUpperStarSingleIso Λ f N').inv := by
  rw [← reassoc_of% (leftDerivedUpperStarSingleIso_hom_naturality Λ f g), Iso.hom_inv_id,
    Category.comp_id]

/-- At a point `y` fixed by `f` (`y = y ≫ f`), the identification of the derived pullbacks along
`y` and `y ≫ f`, the composition isomorphism `L(y ≫ f)^* ≅ Lf^* ⋙ Ly^*` and `Ly^*` of a morphism
`f^* M ⟶ N` in degree zero, on a module object `M` in degree zero, is the corresponding
composite of module objects in degree zero, conjugated by `leftDerivedUpperStarSingleIso`. -/
theorem eqToHom_comp_leftDerivedUpperStarComp_single {X Y : Scheme.{u}} (y : X ⟶ Y) (f : Y ⟶ Y)
    (hfix : y = y ≫ f)
    (M N : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y))
    (E : (f)^*⟦Λ⟧.obj M ⟶ N) :
    eqToHom (congrArg (fun z ↦ (z)^*⟦Λ⟧.leftDerivedFunctor.obj
        ((DerivedCategory.singleFunctor _ 0).obj M)) hfix) ≫
        (CondensedRing.leftDerivedUpperStarComp Λ y f).hom.app
          ((DerivedCategory.singleFunctor _ 0).obj M) ≫
        (y)^*⟦Λ⟧.leftDerivedFunctor.map
          ((leftDerivedUpperStarSingleIso Λ f M).hom ≫ (DerivedCategory.singleFunctor _ 0).map E) =
      (leftDerivedUpperStarSingleIso Λ y M).hom ≫
        (DerivedCategory.singleFunctor _ 0).map
          (eqToHom (congrArg (fun z ↦ (z)^*⟦Λ⟧.obj M) hfix) ≫
            (upperStarComp Λ y f).hom.app M ≫ (y)^*⟦Λ⟧.map E) ≫
        (leftDerivedUpperStarSingleIso Λ y N).inv := by
  rw [Functor.map_comp, leftDerivedFunctor_map_singleFunctor_map, reassoc_of%
      (leftDerivedUpperStarComp_hom_app_single Λ y f M),
    reassoc_of% (eqToHom_comp_leftDerivedUpperStarSingleIso_hom Λ hfix M)]
  simp only [Functor.map_comp, Category.assoc]

/-- Cancelling an isomorphism inside a functor. -/
theorem comp_map_inv_comp_map_hom_comp {C D : Type*} [Category C] [Category D] (L : C ⥤ D)
    {A B Z' : C} (e : A ≅ B) (Z : B ⟶ Z') {W : D} (p : W ⟶ L.obj B) :
    (p ≫ L.map e.inv) ≫ L.map (e.hom ≫ Z) = p ≫ L.map Z := by
  rw [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_assoc]

end Derived

section Comparison

variable {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 K : Type u} [CommRing 𝒪] [IsLocalRing 𝒪] [Field K]
  [Algebra 𝒪 K] {P : CoefficientPresentation ℓ 𝒪 K} {Ω : Type u} [Field Ω]
  [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)]

/-- The stalk comparisons of `D` at two equal points differ by the identification of the two
étale stalks through `inverseImageCongr` and of the two derived stalks. -/
theorem stalkIso_inv_comp_congr_comp_stalkIso_hom
    (D : ComparisonData.{u, wX, wY, wR} P (Ω := Ω)) (X : SeparatedFiniteType Ω) {Ω' : Type u}
    [Field Ω'] [IsSepClosed Ω'] [Fact (ringChar Ω' ≠ ℓ)] {x x' : Spec (.of Ω') ⟶ X.base.left}
    (h : x = x') (S : LisseSystems 𝒪 X.base.left) :
    (D.stalkIso X x).inv.app S ≫
        (extendedLambdaModules P).map (Functor.whiskerLeft S.obj
          (Functor.whiskerRight (inverseImageCongr 𝒪 h).hom (sections (Spec (.of Ω')) 𝒪))) ≫
        (D.stalkIso X x').hom.app S =
      eqToHom (by rw [h]) := by
  subst h
  rw [inverseImageCongr_refl]
  simp only [Iso.refl_hom, Functor.whiskerRight_id', Functor.whiskerLeft_id', eqToHom_refl]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_app]

/-- **The local operator through the comparison data.** At a point `x` fixed by `f`, the
scalar extension of the local operator of `φ : f^* S ⟶ S` for the identity correspondence,
carried by `D.stalkIso X x`, is the derived stalk at `x` of the map of realizations
`D.realization.pullbackCoefficient f φ`, after the identification of the derived stalks at `x`
and at `x ≫ f` and the composition isomorphism `proEtaleStalkComp`. -/
theorem stalkIso_inv_comp_localOperator_comp_stalkIso_hom
    (D : ComparisonData.{u, wX, wY, wR} P (Ω := Ω)) (X : SeparatedFiniteType Ω)
    (f : X.base ⟶ X.base) {Ω' : Type u} [Field Ω'] [IsSepClosed Ω'] [Fact (ringChar Ω' ≠ ℓ)]
    (x : Spec (.of Ω') ⟶ X.base.left) (hx : x ≫ 𝟙 _ = (x ≫ 𝟙 _) ≫ f.left)
    (hfix : x = x ≫ f.left) (S : LisseSystems 𝒪 X.base.left)
    (φ : (D.realization.pull f.left).obj S ⟶ S) :
    (D.stalkIso X x).inv.app S ≫
        (extendedLambdaModules P).map
          (Functor.isoWhiskerRight (Functor.isoWhiskerLeft S.obj (inverseImageId 𝒪 X.base.left) ≪≫
            Functor.rightUnitor S.obj)
              (inverseImage x 𝒪 ⋙ sections (Spec (.of Ω')) 𝒪)).inv ≫
        (extendedLambdaModules P).map (localOperator (S := S.obj) φ.hom (𝟙 _) x hx) ≫
        (extendedLambdaModules P).map
          (Functor.isoWhiskerRight (Functor.isoWhiskerLeft S.obj (inverseImageId 𝒪 X.base.left) ≪≫
            Functor.rightUnitor S.obj)
              (inverseImage x 𝒪 ⋙ sections (Spec (.of Ω')) 𝒪)).hom ≫
        (D.stalkIso X x).hom.app S =
      eqToHom (by rw [← hfix]; rfl) ≫
          (proEtaleStalkComp ℓ x f ((D.realization.realize X).obj S) 0).hom ≫
        (proEtaleStalk ℓ x 0).map (D.realization.pullbackCoefficient f φ) := by
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc,
    localOperator_id_eq (hx := hx) (h := hfix)]
  have hst := D.stalkPullback f x S
  have hnat := (D.stalkIso X x).hom.naturality φ
  simp only [Functor.comp_map] at hnat
  have htr := stalkIso_inv_comp_congr_comp_stalkIso_hom D X hfix S
  simp only [Functor.map_comp, Category.assoc]
  erw [hnat]
  erw [reassoc_of% hst]
  rw [reassoc_of% htr, RealizationData.pullbackCoefficient, Functor.map_comp]

/-- The identification of the derived stalks at two equal points is natural. -/
theorem proEtaleStalk_map_comp_eqToHom {X : Scheme.{u}} {Ω' : Type u} [Field Ω']
    [Fact (ringChar Ω' ≠ ℓ)] {x x' : Spec (.of Ω') ⟶ X} (h : x = x') {M N : Realized ℓ X}
    (g : M ⟶ N) :
    (proEtaleStalk ℓ x 0).map g ≫ eqToHom (by rw [h]) =
      eqToHom (by rw [h]) ≫ (proEtaleStalk ℓ x' 0).map g := by
  subst h
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]

/-- `proEtaleStalkComp` is natural in the realization. -/
theorem proEtaleStalkComp_hom_naturality {X Y : SeparatedFiniteType Ω} {Ω' : Type u} [Field Ω']
    [Fact (ringChar Ω' ≠ ℓ)] (x : Spec (.of Ω') ⟶ Y.base.left) (f : Y.base ⟶ X.base)
    {M N : Realized ℓ X.base.left} (g : M ⟶ N) :
    (proEtaleStalk ℓ (x ≫ f.left) 0).map g ≫ (proEtaleStalkComp ℓ x f N 0).hom =
      (proEtaleStalkComp ℓ x f M 0).hom ≫
        (proEtaleStalk ℓ x 0).map ((ordinaryPullback ℓ f).map g) := by
  simp only [proEtaleStalkComp, proEtaleStalk, Functor.mapIso_hom, Iso.trans_hom,
    Functor.comp_map, Iso.app_hom, Iso.symm_hom, ← Functor.map_comp, Category.assoc]
  congr 1
  have h1 := (CondensedRing.leftDerivedUpperStarComp (Profinite.padicAlgClRingObj ℓ) x
    f.left).hom.naturality ((ProEtale.boundedConstructible (rationalRing ℓ X.base.left)).ι.map g)
  erw [reassoc_of% h1]
  congr 1
  have h :=(boundedConstructibleUpperStarCompatibility (Profinite.padicAlgClRingObj ℓ) ℓ
      f).inv.naturality g
  simp only [Functor.comp_map] at h
  simp only [← Functor.map_comp]
  rw [h]

end Comparison

section Single

variable {k : Type u} [Field k] [Finite k] {X₀ : Scheme.{u}} [X₀.Over (Spec (.of k))]
  [LocallyOfFiniteType (X₀ ↘ Spec (.of k))] [QuasiCompact (X₀ ↘ Spec (.of k))]
  [IsSeparated (X₀ ↘ Spec (.of k))]
  {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]

/-- The identification of the derived stalks at equal points is the graded piece of the
identification of the derived pullbacks. -/
theorem eqToHom_proEtaleStalk_obj {X : Scheme.{u}} {Ω' : Type u} [Field Ω']
    [Fact (ringChar Ω' ≠ ℓ)] {x x' : Spec (.of Ω') ⟶ X} (h : x = x') (C : Realized ℓ X) :
    eqToHom (congrArg (fun z ↦ (proEtaleStalk ℓ z 0).obj C) h) =
      (gradedHom ℓ Ω' (-0)).map (eqToHom (congrArg (fun z ↦
        (upperStar (Profinite.padicAlgClRingObj ℓ) z).leftDerivedFunctor.obj
          ((ProEtale.boundedConstructible (rationalRing ℓ X)).ι.obj C)) h)) := by
  subst h
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id]
  rfl

omit [Finite k] [Fact (ringChar k ≠ ℓ)] in
/-- The inclusion of the bounded constructible category, applied to `singlePullbackIso`. -/
theorem ι_map_singlePullbackIso_hom
    (M : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (geometricFibre k X₀).base.left)
      Ab.{u + 1}) (rationalRing ℓ (geometricFibre k X₀).base.left))
    (hM : IsConstructibleModuleObject (rationalRing ℓ (geometricFibre k X₀).base.left) M)
    (Fj : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base) :
    (ProEtale.boundedConstructible _).ι.map (singlePullbackIso M hM Fj).hom =
      (boundedConstructibleUpperStarCompatibility (Profinite.padicAlgClRingObj ℓ) ℓ Fj).hom.app
          ⟨(DerivedCategory.singleFunctor _ 0).obj M,
            boundedConstructible_singleFunctor_obj _ _ 0 _ hM⟩ ≫
        (leftDerivedUpperStarSingleIso (Profinite.padicAlgClRingObj ℓ) Fj.left M).hom := by
  rw [singlePullbackIso, boundedConstructibleUpperStarSingleFunctorIso,
    Functor.FullyFaithful.preimageIso_hom, Functor.FullyFaithful.map_preimage]
  rfl

omit [Finite k] [Fact (ringChar k ≠ ℓ)] [Fact (ringChar (AlgebraicClosure k)).Prime]
  [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)] in
/-- The inclusion of the bounded constructible category, applied to `singleIso`. -/
theorem ι_map_singleIso_hom
    {M N : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (geometricFibre k X₀).base.left)
      Ab.{u + 1}) (rationalRing ℓ (geometricFibre k X₀).base.left)}
    (hM : IsConstructibleModuleObject (rationalRing ℓ (geometricFibre k X₀).base.left) M)
    (hN : IsConstructibleModuleObject (rationalRing ℓ (geometricFibre k X₀).base.left) N)
    (e : M ≅ N) :
    (ProEtale.boundedConstructible _).ι.map (singleIso hM hN e).hom =
      (DerivedCategory.singleFunctor _ 0).map e.hom := by
  rw [singleIso, Functor.FullyFaithful.preimageIso_hom, Functor.FullyFaithful.map_preimage]
  rfl

set_option maxHeartbeats 1000000 in
/-- **The derived stalk of the Weil structure.** At a geometric point `y` fixed by the lift `Fj`,
the identification of the derived stalks at `y` and `y ≫ Fj`, followed by `proEtaleStalkComp`
and the derived stalk at `y` of `derivedFrobeniusIso`, is the graded piece of the endomorphism of
`y^*` of the condensed carrier in degree zero given by `y^* = (y ≫ Fj)^* ≅ Fj^* ⋙ y^*` and `y^*`
of `fibreFrobeniusPullbackIso` and `condensedFrobeniusPowIso`. -/
theorem proEtaleStalk_derivedFrobeniusIso (F : WeilSheaf k ℓ X₀)
    (hF : IsConstructibleModuleObject (rationalRing ℓ (geometricFibre k X₀).base.left)
      (condensedCarrier F)) (j : ℕ)
    (Fj : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base)
    (hFr : Fj.left = fibreAbsoluteFrobenius k X₀ j ≫ (fibreGaloisFrobenius k X₀ j).hom)
    (y : Spec (@CommRingCat.of (AlgebraicClosure k) Field.toCommRing) ⟶
      (geometricFibre k X₀).base.left)
    (hfix : y = y ≫ Fj.left) :
    eqToHom (congrArg (fun z ↦ (proEtaleStalk ℓ z 0).obj (derivedCarrier F hF)) hfix) ≫
        (proEtaleStalkComp ℓ y Fj (derivedCarrier F hF) 0).hom ≫
        (proEtaleStalk ℓ y 0).map (derivedFrobeniusIso F hF j Fj hFr).hom =
      (gradedHom ℓ (AlgebraicClosure k) (-0)).map
        ((leftDerivedUpperStarSingleIso (Profinite.padicAlgClRingObj ℓ) y
            (condensedCarrier F)).hom ≫
          (DerivedCategory.singleFunctor _ 0).map
            (eqToHom (congrArg (fun z ↦ (upperStar (Profinite.padicAlgClRingObj ℓ) z).obj
                (condensedCarrier F)) hfix) ≫
              (upperStarComp (Profinite.padicAlgClRingObj ℓ) y Fj.left).hom.app
                (condensedCarrier F) ≫
              (upperStar (Profinite.padicAlgClRingObj ℓ) y).map
                ((fibreFrobeniusPullbackIso j Fj hFr).hom.app (condensedCarrier F) ≫
                  (condensedFrobeniusPowIso F j).hom)) ≫
          (leftDerivedUpperStarSingleIso (Profinite.padicAlgClRingObj ℓ) y
            (condensedCarrier F)).inv) := by
  have he : eqToHom (congrArg (fun z ↦ (proEtaleStalk ℓ z 0).obj (derivedCarrier F hF)) hfix) =
      (gradedHom ℓ (AlgebraicClosure k) (-0)).map (eqToHom (congrArg (fun z ↦
        (upperStar (Profinite.padicAlgClRingObj ℓ) z).leftDerivedFunctor.obj
          ((DerivedCategory.singleFunctor _ 0).obj (condensedCarrier F))) hfix)) :=
    eqToHom_proEtaleStalk_obj hfix _
  have hc : (proEtaleStalkComp ℓ y Fj (derivedCarrier F hF) 0).hom =
      (gradedHom ℓ (AlgebraicClosure k) (-0)).map
        ((CondensedRing.leftDerivedUpperStarComp (Profinite.padicAlgClRingObj ℓ) y Fj.left).hom.app
            ((DerivedCategory.singleFunctor _ 0).obj (condensedCarrier F)) ≫
          (upperStar (Profinite.padicAlgClRingObj ℓ) y).leftDerivedFunctor.map
            ((boundedConstructibleUpperStarCompatibility (Profinite.padicAlgClRingObj ℓ) ℓ
              Fj).inv.app (derivedCarrier F hF))) :=
    rfl
  have hd : (proEtaleStalk ℓ y 0).map (derivedFrobeniusIso F hF j Fj hFr).hom =
      (gradedHom ℓ (AlgebraicClosure k) (-0)).map
        ((upperStar (Profinite.padicAlgClRingObj ℓ) y).leftDerivedFunctor.map
          ((ProEtale.boundedConstructible _).ι.map (derivedFrobeniusIso F hF j Fj hFr).hom)) :=
    rfl
  have h0 : (derivedFrobeniusIso F hF j Fj hFr).hom =
      (singlePullbackIso (condensedCarrier F) hF Fj).hom ≫
        (singleIso (IsConstructibleModuleObject.upperStar _ Fj.left hF) hF
          ((fibreFrobeniusPullbackIso j Fj hFr).app (condensedCarrier F) ≪≫
            condensedFrobeniusPowIso F j)).hom :=
    rfl
  have hι : (ProEtale.boundedConstructible _).ι.map (derivedFrobeniusIso F hF j Fj hFr).hom =
      (boundedConstructibleUpperStarCompatibility (Profinite.padicAlgClRingObj ℓ) ℓ Fj).hom.app
          (derivedCarrier F hF) ≫
        (leftDerivedUpperStarSingleIso (Profinite.padicAlgClRingObj ℓ) Fj.left
          (condensedCarrier F)).hom ≫
        (DerivedCategory.singleFunctor _ 0).map
          ((fibreFrobeniusPullbackIso j Fj hFr).hom.app (condensedCarrier F) ≫
            (condensedFrobeniusPowIso F j).hom) := by
    have h1 := ι_map_singlePullbackIso_hom (condensedCarrier F) hF Fj
    have h2 := ι_map_singleIso_hom (IsConstructibleModuleObject.upperStar _ Fj.left hF) hF
      ((fibreFrobeniusPullbackIso j Fj hFr).app (condensedCarrier F) ≪≫
        condensedFrobeniusPowIso F j)
    rw [Iso.trans_hom, Iso.app_hom] at h2
    rw [h0, Functor.map_comp]
    exact (congrArg₂ (fun a b ↦ a ≫ b) h1 h2).trans (Category.assoc _ _ _)
  have hinner : eqToHom (congrArg (fun z ↦
        (upperStar (Profinite.padicAlgClRingObj ℓ) z).leftDerivedFunctor.obj
          ((DerivedCategory.singleFunctor _ 0).obj (condensedCarrier F))) hfix) ≫
      ((CondensedRing.leftDerivedUpperStarComp (Profinite.padicAlgClRingObj ℓ) y Fj.left).hom.app
          ((DerivedCategory.singleFunctor _ 0).obj (condensedCarrier F)) ≫
        (upperStar (Profinite.padicAlgClRingObj ℓ) y).leftDerivedFunctor.map
          ((boundedConstructibleUpperStarCompatibility (Profinite.padicAlgClRingObj ℓ) ℓ
            Fj).inv.app (derivedCarrier F hF))) ≫
      (upperStar (Profinite.padicAlgClRingObj ℓ) y).leftDerivedFunctor.map
        ((boundedConstructibleUpperStarCompatibility (Profinite.padicAlgClRingObj ℓ) ℓ Fj).hom.app
            (derivedCarrier F hF) ≫
          (leftDerivedUpperStarSingleIso (Profinite.padicAlgClRingObj ℓ) Fj.left
            (condensedCarrier F)).hom ≫
          (DerivedCategory.singleFunctor _ 0).map
            ((fibreFrobeniusPullbackIso j Fj hFr).hom.app (condensedCarrier F) ≫
              (condensedFrobeniusPowIso F j).hom)) =
      (leftDerivedUpperStarSingleIso (Profinite.padicAlgClRingObj ℓ) y
            (condensedCarrier F)).hom ≫
          (DerivedCategory.singleFunctor _ 0).map
            (eqToHom (congrArg (fun z ↦ (upperStar (Profinite.padicAlgClRingObj ℓ) z).obj
                (condensedCarrier F)) hfix) ≫
              (upperStarComp (Profinite.padicAlgClRingObj ℓ) y Fj.left).hom.app
                (condensedCarrier F) ≫
              (upperStar (Profinite.padicAlgClRingObj ℓ) y).map
                ((fibreFrobeniusPullbackIso j Fj hFr).hom.app (condensedCarrier F) ≫
                  (condensedFrobeniusPowIso F j).hom)) ≫
          (leftDerivedUpperStarSingleIso (Profinite.padicAlgClRingObj ℓ) y
            (condensedCarrier F)).inv := by
    exact (congrArg (fun t ↦ eqToHom (congrArg (fun z ↦
        (upperStar (Profinite.padicAlgClRingObj ℓ) z).leftDerivedFunctor.obj
          ((DerivedCategory.singleFunctor _ 0).obj (condensedCarrier F))) hfix) ≫ t)
      (comp_map_inv_comp_map_hom_comp (upperStar (Profinite.padicAlgClRingObj ℓ)
          y).leftDerivedFunctor
        ((boundedConstructibleUpperStarCompatibility (Profinite.padicAlgClRingObj ℓ) ℓ Fj).app
          (derivedCarrier F hF))
        ((leftDerivedUpperStarSingleIso (Profinite.padicAlgClRingObj ℓ) Fj.left
            (condensedCarrier F)).hom ≫
          (DerivedCategory.singleFunctor _ 0).map
            ((fibreFrobeniusPullbackIso j Fj hFr).hom.app (condensedCarrier F) ≫
              (condensedFrobeniusPowIso F j).hom))
        ((CondensedRing.leftDerivedUpperStarComp (Profinite.padicAlgClRingObj ℓ) y Fj.left).hom.app
            ((DerivedCategory.singleFunctor _ 0).obj (condensedCarrier F))))).trans
      (eqToHom_comp_leftDerivedUpperStarComp_single (Profinite.padicAlgClRingObj ℓ) y Fj.left hfix
        (condensedCarrier F) (condensedCarrier F)
        ((fibreFrobeniusPullbackIso j Fj hFr).hom.app (condensedCarrier F) ≫
          (condensedFrobeniusPowIso F j).hom))
  calc _ = (gradedHom ℓ (AlgebraicClosure k) (-0)).map (eqToHom (congrArg (fun z ↦
        (upperStar (Profinite.padicAlgClRingObj ℓ) z).leftDerivedFunctor.obj
          ((DerivedCategory.singleFunctor _ 0).obj (condensedCarrier F))) hfix)) ≫
      (gradedHom ℓ (AlgebraicClosure k) (-0)).map
        ((CondensedRing.leftDerivedUpperStarComp (Profinite.padicAlgClRingObj ℓ) y Fj.left).hom.app
            ((DerivedCategory.singleFunctor _ 0).obj (condensedCarrier F)) ≫
          (upperStar (Profinite.padicAlgClRingObj ℓ) y).leftDerivedFunctor.map
            ((boundedConstructibleUpperStarCompatibility (Profinite.padicAlgClRingObj ℓ) ℓ
              Fj).inv.app (derivedCarrier F hF))) ≫
      (gradedHom ℓ (AlgebraicClosure k) (-0)).map
        ((upperStar (Profinite.padicAlgClRingObj ℓ) y).leftDerivedFunctor.map
          ((ProEtale.boundedConstructible _).ι.map (derivedFrobeniusIso F hF j Fj hFr).hom)) :=
        congrArg₂ (fun a b ↦ a ≫ b) he (congrArg₂ (fun a b ↦ a ≫ b) hc hd)
    _ = _ := by
        rw [← Functor.map_comp, ← Functor.map_comp, hι]
        exact congrArg (gradedHom ℓ (AlgebraicClosure k) (-0)).map hinner

end Single

section Bridge

variable {k : Type u} [Field k] [Finite k] {X₀ : Scheme.{u}} [X₀.Over (Spec (.of k))]
  [LocallyOfFiniteType (X₀ ↘ Spec (.of k))] [QuasiCompact (X₀ ↘ Spec (.of k))]
  [IsSeparated (X₀ ↘ Spec (.of k))]
  {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
  {𝒪 K : Type u} [CommRing 𝒪] [IsLocalRing 𝒪] [Field K] [Algebra 𝒪 K]
  {P : CoefficientPresentation ℓ 𝒪 K}
  {D : ComparisonData.{u, wX, wY, wR} P (Ω := AlgebraicClosure k)} {L : LisseSystems 𝒪 X₀}

omit [Finite k] [Fact (ringChar (AlgebraicClosure k)).Prime] in
/-- A geometric point fixed by `Fj` satisfies `y = y ≫ Fj`. -/
theorem fixedPoint_eq_comp {Fj : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base}
    (y : fixedPoints (geometricFibre k X₀).base.hom (𝟙 _) (𝟙 _) Fj.left) :
    y.1 = y.1 ≫ Fj.left := by
  have h := y.2.2
  simpa only [Category.comp_id] using h

/-- **The stalk operator is the derived stalk of the Weil structure.** For `j > 0`, a lift `Fj`
of the `j`-th Frobenius power and a geometric point `y` fixed by `Fj`, the stalk operator of
`W` is the identification of the derived stalks of the derived carrier at `y` and at `y ≫ Fj`,
followed by `proEtaleStalkComp` and the derived stalk at `y` of `derivedFrobeniusIso`. -/
theorem WeilSheafData.stalkOperator_eq (W : WeilSheafData X₀ D L) (j : ℕ) (hj : 0 < j)
    (Fj : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base)
    (hFj : Fj.left ≫ (X₀ ↘ Spec (.of k)).geometricFiberProj =
      (X₀ ↘ Spec (.of k)).geometricFiberProj ≫
        End.asHom (End.of (X₀ ↘ Spec (.of k)).modelFrobenius ^ j))
    (y : fixedPoints (geometricFibre k X₀).base.hom (𝟙 _) (𝟙 _) Fj.left) :
    W.stalkOperator j Fj hFj y =
      eqToHom (congrArg (fun z ↦ (proEtaleStalk ℓ z 0).obj
          (derivedCarrier W.weilSheaf W.constructible)) (fixedPoint_eq_comp y)) ≫
        (proEtaleStalkComp ℓ y.1 Fj (derivedCarrier W.weilSheaf W.constructible) 0).hom ≫
        (proEtaleStalk ℓ y.1 0).map (derivedFrobeniusIso W.weilSheaf W.constructible j Fj
          (fibreFrobeniusLift_left_eq X₀ j Fj hFj)).hom := by
  have key := stalkIso_inv_comp_localOperator_comp_stalkIso_hom D (geometricFibre k X₀) Fj y.1
    y.2.2 (fixedPoint_eq_comp y) (fibreSystem X₀ D.realization L)
    (fibreFrobeniusCoefficient X₀ D.realization L j Fj hFj)
  rw [W.frobenius j hj Fj hFj (fibreFrobeniusLift_left_eq X₀ j Fj hFj)] at key
  rw [WeilSheafData.stalkOperator]
  erw [reassoc_of% key]
  rw [reassoc_of% (proEtaleStalk_map_comp_eqToHom (fixedPoint_eq_comp y) W.iso.inv),
    reassoc_of% (proEtaleStalkComp_hom_naturality y.1 Fj W.iso.inv)]
  simp only [← Functor.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    ← Functor.map_comp_assoc, CategoryTheory.Functor.map_id, Category.id_comp]

/-- **The stalk operator as a graded piece.** The stalk operator of `W` at a geometric point `y`
fixed by a lift `Fj` of the `j`-th Frobenius power is the graded piece in degree zero of the
endomorphism `y^* = (y ≫ Fj)^* ≅ Fj^* ⋙ y^*`, `y^*` of `fibreFrobeniusPullbackIso` and
`condensedFrobeniusPowIso` of `y^*` of the condensed carrier, placed in degree zero. -/
theorem WeilSheafData.stalkOperator_eq_gradedHom_map (W : WeilSheafData X₀ D L) (j : ℕ)
    (hj : 0 < j) (Fj : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base)
    (hFj : Fj.left ≫ (X₀ ↘ Spec (.of k)).geometricFiberProj =
      (X₀ ↘ Spec (.of k)).geometricFiberProj ≫
        End.asHom (End.of (X₀ ↘ Spec (.of k)).modelFrobenius ^ j))
    (y : fixedPoints (geometricFibre k X₀).base.hom (𝟙 _) (𝟙 _) Fj.left) :
    W.stalkOperator j Fj hFj y =
      (gradedHom ℓ (AlgebraicClosure k) (-0)).map
        ((leftDerivedUpperStarSingleIso (Profinite.padicAlgClRingObj ℓ) y.1
            (condensedCarrier W.weilSheaf)).hom ≫
          (DerivedCategory.singleFunctor _ 0).map
            (eqToHom (congrArg (fun z ↦ (upperStar (Profinite.padicAlgClRingObj ℓ) z).obj
                (condensedCarrier W.weilSheaf)) (fixedPoint_eq_comp y)) ≫
              (upperStarComp (Profinite.padicAlgClRingObj ℓ) y.1 Fj.left).hom.app
                (condensedCarrier W.weilSheaf) ≫
              (upperStar (Profinite.padicAlgClRingObj ℓ) y.1).map
                ((fibreFrobeniusPullbackIso j Fj (fibreFrobeniusLift_left_eq X₀ j Fj hFj)).hom.app
                    (condensedCarrier W.weilSheaf) ≫
                  (condensedFrobeniusPowIso W.weilSheaf j).hom)) ≫
          (leftDerivedUpperStarSingleIso (Profinite.padicAlgClRingObj ℓ) y.1
            (condensedCarrier W.weilSheaf)).inv) :=
  (WeilSheafData.stalkOperator_eq W j hj Fj hFj y).trans
    (proEtaleStalk_derivedFrobeniusIso W.weilSheaf W.constructible j Fj
      (fibreFrobeniusLift_left_eq X₀ j Fj hFj) y.1 (fixedPoint_eq_comp y))

end Bridge

end Langlands.Geometry.LambdaAdicWeilSheaf
