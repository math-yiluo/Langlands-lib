import Langlands.Geometry.LambdaAdicProperComparisonReduction
import WeilConjectures.CategoryTheory.DerivedCategory.ProjectiveSingleHom
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.IntegralLisseLocalStructureAux
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.SepClosedProjective

/-!
# Integral direct-image cohomology and Ext
-/

noncomputable section

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Geometry.LambdaAdicRealization

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Opposite
open _root_.AlgebraicGeometry.ProEtale.CondensedRing

attribute [local instance 30000] cohomologyPullbackReductionDerived

private def precompIsoAddEquiv {C : Type*} [Category C] [Preadditive C] {A B D : C}
    (e : A ≅ B) : (B ⟶ D) ≃+ (A ⟶ D) where
  toFun x := e.hom ≫ x
  invFun x := e.inv ≫ x
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by simp only [Preadditive.comp_add]

private def postcompIsoAddEquiv {C : Type*} [Category C] [Preadditive C] {A B D : C}
    (e : B ≅ D) : (A ⟶ B) ≃+ (A ⟶ D) where
  toFun x := x ≫ e.hom
  invFun x := x ≫ e.inv
  left_inv x := by simp [Category.assoc]
  right_inv x := by simp [Category.assoc]
  map_add' x y := by simp only [Preadditive.add_comp]

section Projective

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
  (U : C) [Projective U] (i : ℤ)

/-- Cohomology in degree `i` represents maps from a projective object into a shifted complex. -/
def projectiveSingleHomologyAddEquiv (D : DerivedCategory C) :
    ((DerivedCategory.singleFunctor C 0).obj U ⟶ D⟦i⟧) ≃+
      (U ⟶ (DerivedCategory.homologyFunctor C i).obj D) :=
  (show ((DerivedCategory.singleFunctor C 0).obj U ⟶ D⟦i⟧) ≃+
        (U ⟶ (DerivedCategory.homologyFunctor C 0).obj (D⟦i⟧)) from
    { toEquiv := DerivedCategory.singleFunctorZeroHomEquiv U (D⟦i⟧)
      map_add' := fun x y ↦ by
        change DerivedCategory.singleFunctorZeroHomEquiv U _ (x + y) =
          DerivedCategory.singleFunctorZeroHomEquiv U _ x +
            DerivedCategory.singleFunctorZeroHomEquiv U _ y
        simp only [DerivedCategory.singleFunctorZeroHomEquiv_apply, Functor.map_add,
          Preadditive.comp_add] }).trans
    (postcompIsoAddEquiv (((DerivedCategory.homologyFunctor C 0).shiftIso i 0 i
      (add_zero i)).app D))

theorem projectiveSingleHomologyAddEquiv_naturality {D D' : DerivedCategory C} (f : D ⟶ D')
    (x : (DerivedCategory.singleFunctor C 0).obj U ⟶ D⟦i⟧) :
    projectiveSingleHomologyAddEquiv U i D' (x ≫ f⟦i⟧') =
      projectiveSingleHomologyAddEquiv U i D x ≫ (DerivedCategory.homologyFunctor C i).map f := by
  simp only [projectiveSingleHomologyAddEquiv, AddEquiv.trans_apply, postcompIsoAddEquiv,
    AddEquiv.coe_mk, Equiv.coe_fn_mk,
    DerivedCategory.singleFunctorZeroHomEquiv_apply, Iso.app_hom, Functor.map_comp, Category.assoc]
  let θ := (DerivedCategory.homologyFunctor C 0).shiftIso i 0 i (add_zero i)
  have h : (DerivedCategory.homologyFunctor C 0).map ((shiftFunctor _ i).map f) ≫ θ.hom.app D' =
      θ.hom.app D ≫ (DerivedCategory.homologyFunctor C i).map f :=
    θ.hom.naturality f
  exact congrArg (fun t ↦ (DerivedCategory.singleFunctorCompHomologyFunctorIso C 0).inv.app U ≫
    (DerivedCategory.homologyFunctor C 0).map x ≫ t) h

end Projective

private def adjointShiftAddEquiv {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] [HasShift C ℤ] [HasShift D ℤ]
    {L : C ⥤ D} {R : D ⥤ C} [L.Additive] [R.CommShift ℤ] (adj : L ⊣ R)
    {A : C} {B : D} (e : L.obj A ≅ B) (i : ℤ) (M : D) :
    (B ⟶ M⟦i⟧) ≃+ (A ⟶ (shiftFunctor C i).obj (R.obj M)) :=
  (precompIsoAddEquiv e).trans
    ((adj.homAddEquiv A (M⟦i⟧)).trans (postcompIsoAddEquiv ((R.commShiftIso i).app M)))

private theorem adjointShiftAddEquiv_naturality {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] [HasShift C ℤ] [HasShift D ℤ]
    {L : C ⥤ D} {R : D ⥤ C} [L.Additive] [R.CommShift ℤ] (adj : L ⊣ R)
    {A : C} {B : D} (e : L.obj A ≅ B) (i : ℤ) {M N : D} (f : M ⟶ N) (x : B ⟶ M⟦i⟧) :
    adjointShiftAddEquiv adj e i N (x ≫ f⟦i⟧') =
      adjointShiftAddEquiv adj e i M x ≫ (shiftFunctor C i).map (R.map f) := by
  change adj.homEquiv A (N⟦i⟧) (e.hom ≫ x ≫ f⟦i⟧') ≫ (R.commShiftIso i).hom.app N =
    (adj.homEquiv A (M⟦i⟧) (e.hom ≫ x) ≫ (R.commShiftIso i).hom.app M) ≫
      (shiftFunctor C i).map (R.map f)
  rw [← Category.assoc e.hom, adj.homEquiv_naturality_right, Category.assoc,
    R.commShiftIso_hom_naturality, Category.assoc]

section Pullback

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

local notation "ModAt" Z => Mod (Sheaf (Scheme.ProEt.topology Z) _) (ProEtale.condensedRingObj Λ Z)
local notation "U" Z => Mod.regular (ProEtale.condensedRingObj Λ Z)

/-- Derived inverse image sends the regular module in degree zero to the regular module
in degree zero. -/
def derivedUpperStarRegularSingleIso {Y X : Scheme.{u}} (f : Y ⟶ X) :
    (upperStar Λ f).leftDerivedFunctor.obj ((DerivedCategory.singleFunctor (ModAt X) 0).obj (U X))
      ≅ (DerivedCategory.singleFunctor (ModAt Y) 0).obj (U Y) :=
  (leftDerivedUpperStarIsoMapDerivedCategory Λ f).app _ ≪≫
    ((upperStar Λ f).mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (DerivedCategory.singleFunctor (ModAt Y) 0).mapIso (upperStarRegularIso Λ f)

end Pullback

section Integral

variable {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 K : Type u} [CommRing 𝒪] [Field K] [Algebra 𝒪 K]
  (P : CoefficientPresentation ℓ 𝒪 K) {Ω : Type u} [Field Ω] [IsSepClosed Ω]

local notation "Λ₀" => Profinite.integersRingObj ℓ P.stage
local notation "ModAt" Z => Mod (Sheaf (Scheme.ProEt.topology Z) _) (integralRing P Z)
set_option quotPrecheck false in
local notation "s" => (point Ω).left
local notation "U" Z => Mod.regular (integralRing P Z)
local notation "S" Z => DerivedCategory.singleFunctor (ModAt Z) 0
local notation "R" a => Functor.rightDerivedFunctor (lowerStar Λ₀ a)

private theorem integralPointRegularProjective : Projective (U s) :=
  ProEtale.projective_regular_of_isSepClosed (k := Ω) _

set_option maxHeartbeats 600000 in
/-- Maps from the integral regular module into the shifted coefficient complex compute
integral direct-image cohomology. -/
def integralDerivedHomCohomologyEquiv (X : SeparatedFiniteType Ω) (i : ℤ)
    (D : DerivedCategory.{u + 1} (ModAt X.base.left)) :
    ((S X.base.left).obj (U X.base.left) ⟶ D⟦i⟧) ≃+
      (integralPushforwardCohomology P X i).obj D := by
  have := integralPointRegularProjective (Ω := Ω) P
  exact (adjointShiftAddEquiv (derivedUpperStarLowerStarAdjunction Λ₀ (toPoint X.base).left)
    (derivedUpperStarRegularSingleIso Λ₀ (toPoint X.base).left) i D).trans
      (projectiveSingleHomologyAddEquiv (U s) i ((R (toPoint X.base).left).obj D))

set_option maxHeartbeats 600000 in
theorem integralDerivedHomCohomologyEquiv_naturality (X : SeparatedFiniteType Ω) (i : ℤ)
    {D D' : DerivedCategory.{u + 1} (ModAt X.base.left)} (f : D ⟶ D')
    (x : (S X.base.left).obj (U X.base.left) ⟶ D⟦i⟧) :
    integralDerivedHomCohomologyEquiv P X i D' (x ≫ f⟦i⟧') =
      (integralPushforwardCohomology P X i).map f (integralDerivedHomCohomologyEquiv P X i D x) := by
  have := integralPointRegularProjective (Ω := Ω) P
  simp only [integralDerivedHomCohomologyEquiv, AddEquiv.trans_apply, adjointShiftAddEquiv_naturality]
  exact projectiveSingleHomologyAddEquiv_naturality (U s) i ((R (toPoint X.base).left).map f) _

/-- The integral cohomology of a module in degree zero is its Ext from the regular module. -/
def integralPushforwardCohomologyExtEquiv (X : SeparatedFiniteType Ω) (q : ℕ)
    (N : ModAt X.base.left) :
    ((DerivedCategory.singleFunctor _ 0 ⋙ integralPushforwardCohomology P X q).obj N) ≃+
      Ext.{u + 1} (U X.base.left) N q :=
  (integralDerivedHomCohomologyEquiv P X q ((S X.base.left).obj N)).symm.trans
    Ext.homAddEquiv.symm

theorem integralPushforwardCohomologyExtEquiv_hom (X : SeparatedFiniteType Ω) (q : ℕ)
    (N : ModAt X.base.left)
    (x : ((DerivedCategory.singleFunctor _ 0 ⋙ integralPushforwardCohomology P X q).obj N)) :
    (integralPushforwardCohomologyExtEquiv P X q N x).hom =
      (integralDerivedHomCohomologyEquiv P X q ((S X.base.left).obj N)).symm x :=
  Ext.homAddEquiv.apply_symm_apply _

private theorem ext_comp_mk₀_hom {C : Type*} [Category C] [Abelian C] [HasExt C]
    [HasDerivedCategory C] {A B B' : C} {q : ℕ} (x : Ext A B q) (f : B ⟶ B') :
    (x.comp (Ext.mk₀ f) (add_zero q)).hom =
      x.hom ≫ (shiftFunctor _ (q : ℤ)).map ((DerivedCategory.singleFunctor C 0).map f) := by
  rw [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.comp_mk₀]

set_option maxHeartbeats 600000 in
/-- On Ext, a coefficient morphism induces postcomposition by its degree-zero Ext class. -/
theorem integralPushforwardCohomologyExtEquiv_naturality (X : SeparatedFiniteType Ω) (q : ℕ)
    {N N' : ModAt X.base.left} (f : N ⟶ N')
    (x : ((DerivedCategory.singleFunctor _ 0 ⋙ integralPushforwardCohomology P X q).obj N)) :
    integralPushforwardCohomologyExtEquiv P X q N'
        ((DerivedCategory.singleFunctor _ 0 ⋙ integralPushforwardCohomology P X q).map f x) =
      (integralPushforwardCohomologyExtEquiv P X q N x).comp (Ext.mk₀ f) (add_zero q) := by
  let e := integralDerivedHomCohomologyEquiv P X (q : ℤ) ((S X.base.left).obj N)
  let e' := integralDerivedHomCohomologyEquiv P X (q : ℤ) ((S X.base.left).obj N')
  apply Ext.ext
  simp only [ext_comp_mk₀_hom, integralPushforwardCohomologyExtEquiv_hom]
  apply e'.injective
  change e' (e'.symm ((integralPushforwardCohomology P X (q : ℤ)).map
    ((S X.base.left).map f) x)) = _
  rw [e'.apply_symm_apply]
  have h := integralDerivedHomCohomologyEquiv_naturality P X (q : ℤ)
    ((S X.base.left).map f) (e.symm x)
  change e' _ = (integralPushforwardCohomology P X (q : ℤ)).map ((S X.base.left).map f)
    (e (e.symm x)) at h
  rw [e.apply_symm_apply] at h
  exact h.symm

end Integral

end Langlands.Geometry.LambdaAdicRealization
