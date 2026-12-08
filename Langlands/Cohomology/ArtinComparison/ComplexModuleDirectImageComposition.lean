import Langlands.Cohomology.ArtinComparison.ComplexModuleMorphisms

/-! # The direct-image comparison along a composite of complex scheme morphisms -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace SheafOfModules
open CategoryTheory.TwoSquare
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Cohomology.ArtinComparison

section Mates

variable {C D E F : Type*} [Category C] [Category D] [Category E] [Category F]
  {G : C ⥤ E} {H H' : D ⥤ F} {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E}

/-- Changing the bottom functor of a square of right adjoints by a natural transformation
changes its mate by the same transformation. -/
theorem mateEquiv_symm_comp_whiskerRight (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (β : TwoSquare R₁ H G R₂) (e : H ⟶ H') :
    (mateEquiv adj₁ adj₂).symm (β ≫ Functor.whiskerRight e R₂) =
      (mateEquiv adj₁ adj₂).symm β ≫ Functor.whiskerLeft L₁ e := by
  ext c
  simp [mateEquiv]

/-- The mate of a vertical composite of squares of right adjoints, followed by a change of
the bottom functor, is the horizontal composite of the mates followed by the same change. -/
theorem mateEquiv_symm_vComp_comp {A B C' D' E' F' : Type*} [Category A] [Category B]
    [Category C'] [Category D'] [Category E'] [Category F']
    {G₁ : A ⥤ C'} {G₂ : C' ⥤ E'} {H₁ : B ⥤ D'} {H₂ : D' ⥤ F'} {K : B ⥤ F'}
    {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C' ⥤ D'} {R₂ : D' ⥤ C'} {L₃ : E' ⥤ F'} {R₃ : F' ⥤ E'}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₃ : L₃ ⊣ R₃)
    (α : TwoSquare R₁ H₁ G₁ R₂) (β : TwoSquare R₂ H₂ G₂ R₃) (e : H₁ ⋙ H₂ ⟶ K) :
    (mateEquiv adj₁ adj₃).symm ((α ≫ᵥ β) ≫ Functor.whiskerRight e R₃) =
      ((mateEquiv adj₁ adj₂).symm α ≫ₕ (mateEquiv adj₂ adj₃).symm β) ≫
        Functor.whiskerLeft L₁ e := by
  rw [mateEquiv_symm_comp_whiskerRight]
  congr 1
  rw [Equiv.symm_apply_eq, mateEquiv_vcomp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end Mates

variable {X Y Z : Over (Spec (.of ℂ))}

/-- The map on complex points of a composite is the composite of the maps. -/
theorem complexPointMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    complexPointMap (f ≫ g) = complexPointMap f ≫ complexPointMap g :=
  (schemePointTopCatFunctor ℂ ℂ).map_comp f g

/-- The analytic preimage of a Zariski open, computed along the two sides of the
naturality square of `complexPointToScheme`. -/
def complexPointSchemePreimageIso (f : X ⟶ Y) :
    Opens.map f.left.base ⋙ Opens.map (complexPointToScheme X) ≅
      Opens.map (complexPointToScheme Y) ⋙ Opens.map (complexPointMap f) :=
  NatIso.ofComponents (fun U ↦ eqToIso (by
    ext x
    change (f.left (complexPointToScheme X x) ∈ U) ↔
      (complexPointToScheme Y (complexPointMap f x) ∈ U)
    exact Iff.of_eq (congrArg (fun q : complexPoints X ⟶ Y.left.toTopCat ↦ q x ∈ U)
      (complexPointToScheme_naturality f).symm)))

set_option backward.isDefEq.respectTransparency false in
/-- The isomorphism `R_X ⋙ f_* ≅ fᵃⁿ_* ⋙ R_Y` of composite direct images whose mate is
`complexModuleDirectImageComparison f`. On sections it is restriction along an equality
of opens of `complexPoints X`. -/
def complexModuleDirectImageSquareIso (f : X ⟶ Y) :
    complexModuleAnalytificationRightAdjoint X ⋙ Scheme.Modules.pushforward f.left ≅
      complexModulePushforward f ⋙ complexModuleAnalytificationRightAdjoint Y := by
  let a := f.left.toRingCatSheafHom
  let b := complexAnalytificationRingMap X
  let c := complexAnalytificationRingMap Y
  let d := complexHolomorphicRingMap f
  letI : (Opens.map f.left.base).IsContinuous (Opens.grothendieckTopology Y.left.toTopCat)
      (Opens.grothendieckTopology X.left.toTopCat) :=
    Functor.isContinuous_of_coverPreserving (compatiblePreserving_opens_map f.left.base)
      (coverPreserving_opens_map f.left.base)
  letI : (Opens.map (complexPointToScheme X)).IsContinuous
      (Opens.grothendieckTopology X.left.toTopCat) (Opens.grothendieckTopology (complexPoints X)) :=
    Functor.isContinuous_of_coverPreserving (compatiblePreserving_opens_map (complexPointToScheme X))
      (coverPreserving_opens_map (complexPointToScheme X))
  letI : (Opens.map (complexPointToScheme Y)).IsContinuous
      (Opens.grothendieckTopology Y.left.toTopCat) (Opens.grothendieckTopology (complexPoints Y)) :=
    Functor.isContinuous_of_coverPreserving (compatiblePreserving_opens_map (complexPointToScheme Y))
      (coverPreserving_opens_map (complexPointToScheme Y))
  letI := Functor.isContinuous_comp (Opens.map f.left.base) (Opens.map (complexPointToScheme X))
    (Opens.grothendieckTopology Y.left.toTopCat) (Opens.grothendieckTopology X.left.toTopCat)
    (Opens.grothendieckTopology (complexPoints X))
  letI := Functor.isContinuous_comp (Opens.map (complexPointToScheme Y)) (Opens.map (complexPointMap f))
    (Opens.grothendieckTopology Y.left.toTopCat) (Opens.grothendieckTopology (complexPoints Y))
    (Opens.grothendieckTopology (complexPoints X))
  refine SheafOfModules.pushforwardComp.{0}
    (F := Opens.map f.left.base) (G := Opens.map (complexPointToScheme X))
    (J := Opens.grothendieckTopology Y.left.toTopCat)
    (K := Opens.grothendieckTopology X.left.toTopCat)
    (K' := Opens.grothendieckTopology (complexPoints X)) a b ≪≫
    SheafOfModules.pushforwardCongr₂ _ (complexPointSchemePreimageIso f) ?_ ≪≫
    (SheafOfModules.pushforwardComp.{0}
      (F := Opens.map (complexPointToScheme Y)) (G := Opens.map (complexPointMap f))
      (J := Opens.grothendieckTopology Y.left.toTopCat)
      (K := Opens.grothendieckTopology (complexPoints Y))
      (K' := Opens.grothendieckTopology (complexPoints X)) c d).symm
  ext U s
  apply Subtype.ext
  funext x
  change complexLocalValue X (f.left ⁻¹ᵁ U.unop) (f.left.app U.unop s) x.1 =
    complexLocalValue Y U.unop s (complexPointMap f x.1)
  exact (complexLocalValue_map f U.unop s x.1).symm

/-- `complexModuleDirectImageComparison f` is the mate of `complexModuleDirectImageSquareIso f`. -/
theorem complexModuleDirectImageComparison_eq_mate (f : X ⟶ Y) :
    complexModuleDirectImageComparison f =
      (mateEquiv (complexModuleAnalytificationAdjunction X)
        (complexModuleAnalytificationAdjunction Y)).symm
          (complexModuleDirectImageSquareIso f).hom :=
  rfl

/-- On sections, the square isomorphism is restriction along an equality of opens. -/
theorem complexModuleDirectImageSquareIso_hom_app_val_app (f : X ⟶ Y) (M U x) :
    ((complexModuleDirectImageSquareIso f).hom.app M).val.app U x =
      M.val.map ((complexPointSchemePreimageIso f).hom.app U.unop).op x :=
  rfl

/-- Analytic preimages along a composite of maps of complex points. -/
def complexPointMapCompPreimageIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    Opens.map (complexPointMap g) ⋙ Opens.map (complexPointMap f) ≅
      Opens.map (complexPointMap (f ≫ g)) :=
  NatIso.ofComponents (fun V ↦ eqToIso (by rw [complexPointMap_comp]; rfl))

set_option backward.isDefEq.respectTransparency false in
/-- Direct image of holomorphic modules along a composite is the composite of the
direct images. On sections it is restriction along an equality of opens. -/
def complexModulePushforwardComp (f : X ⟶ Y) (g : Y ⟶ Z) :
    complexModulePushforward f ⋙ complexModulePushforward g ≅
      complexModulePushforward (f ≫ g) := by
  refine SheafOfModules.pushforwardComp.{0} (F := Opens.map (complexPointMap g))
    (G := Opens.map (complexPointMap f))
    (J := Opens.grothendieckTopology (complexPoints Z))
    (K := Opens.grothendieckTopology (complexPoints Y))
    (K' := Opens.grothendieckTopology (complexPoints X))
    (complexHolomorphicRingMap g) (complexHolomorphicRingMap f) ≪≫
    SheafOfModules.pushforwardCongr₂ _ (complexPointMapCompPreimageIso f g) ?_
  have hx : ∀ y : complexPoints X,
      complexPointMap g (complexPointMap f y) = complexPointMap (f ≫ g) y := fun y ↦ by
    rw [complexPointMap_comp]
    rfl
  ext V s
  apply Subtype.ext
  funext x
  change s.1 ⟨complexPointMap g (complexPointMap f x.1), _⟩ =
    s.1 ⟨complexPointMap (f ≫ g) x.1, _⟩
  exact congrArg s.1 (Subtype.ext (hx x.1))

/-- On sections, the composition isomorphism of analytic direct images is restriction along
an equality of opens. -/
theorem complexModulePushforwardComp_hom_app_val_app (f : X ⟶ Y) (g : Y ⟶ Z) (M U x) :
    ((complexModulePushforwardComp f g).hom.app M).val.app U x =
      M.val.map ((complexPointMapCompPreimageIso f g).hom.app U.unop).op x :=
  rfl

set_option maxHeartbeats 1600000 in
/-- The square of direct images for a composite is the vertical composite of the squares,
followed by the composition isomorphism of analytic direct images. -/
theorem complexModuleDirectImageSquareIso_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (complexModuleDirectImageSquareIso (f ≫ g)).hom =
      ((complexModuleDirectImageSquareIso f).hom ≫ᵥ (complexModuleDirectImageSquareIso g).hom) ≫
        Functor.whiskerRight (complexModulePushforwardComp f g).hom
          (complexModuleAnalytificationRightAdjoint Z) := by
  refine NatTrans.ext (funext fun M ↦ ?_)
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U ↦ ?_)
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  refine (complexModuleDirectImageSquareIso_hom_app_val_app (f ≫ g) M U x).trans ?_
  refine Eq.trans ?_ (show M.val.map
      ((complexPointMapCompPreimageIso f g).hom.app
        ((Opens.map (complexPointToScheme Z)).obj U.unop)).op
      (M.val.map ((Opens.map (complexPointMap f)).map
        ((complexPointSchemePreimageIso g).hom.app U.unop)).op
        (M.val.map ((complexPointSchemePreimageIso f).hom.app
          ((Opens.map g.left.base).obj U.unop)).op x)) = _ from rfl)
  refine Eq.trans ?_ (congrArg (fun y ↦ M.val.map
      ((complexPointMapCompPreimageIso f g).hom.app
        ((Opens.map (complexPointToScheme Z)).obj U.unop)).op y)
    (PresheafOfModules.map_comp_apply M.val
      ((complexPointSchemePreimageIso f).hom.app ((Opens.map g.left.base).obj U.unop)).op
      ((Opens.map (complexPointMap f)).map
        ((complexPointSchemePreimageIso g).hom.app U.unop)).op x))
  refine Eq.trans ?_ (PresheafOfModules.map_comp_apply M.val
    (((complexPointSchemePreimageIso f).hom.app ((Opens.map g.left.base).obj U.unop)).op ≫
      ((Opens.map (complexPointMap f)).map
        ((complexPointSchemePreimageIso g).hom.app U.unop)).op)
    ((complexPointMapCompPreimageIso f g).hom.app
      ((Opens.map (complexPointToScheme Z)).obj U.unop)).op x)
  rfl

set_option maxHeartbeats 1600000 in
/-- The direct-image comparison along a composite is the horizontal composite of the
comparisons, followed by the composition isomorphism of analytic direct images. -/
theorem complexModuleDirectImageComparison_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    complexModuleDirectImageComparison (f ≫ g) =
      (complexModuleDirectImageComparison f ≫ₕ complexModuleDirectImageComparison g) ≫
        Functor.whiskerLeft (complexModuleAnalytification X)
          (complexModulePushforwardComp f g).hom :=
  (congrArg (mateEquiv (complexModuleAnalytificationAdjunction X)
      (complexModuleAnalytificationAdjunction Z)).symm
      (complexModuleDirectImageSquareIso_comp f g)).trans
    (mateEquiv_symm_vComp_comp (complexModuleAnalytificationAdjunction X)
      (complexModuleAnalytificationAdjunction Y) (complexModuleAnalytificationAdjunction Z)
      (complexModuleDirectImageSquareIso f).hom (complexModuleDirectImageSquareIso g).hom
      (complexModulePushforwardComp f g).hom)

/-- If the comparison for `f` is invertible at `F` and the comparison for `g` is invertible
at `f_* F`, then the comparison for `f ≫ g` is invertible at `F`. -/
theorem isIso_complexModuleDirectImageComparison_comp_app (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : X.left.Modules) (hf : IsIso ((complexModuleDirectImageComparison f).app F))
    (hg : IsIso ((complexModuleDirectImageComparison g).app
      ((Scheme.Modules.pushforward f.left).obj F))) :
    IsIso ((complexModuleDirectImageComparison (f ≫ g)).app F) := by
  rw [complexModuleDirectImageComparison_comp]
  simp only [NatTrans.comp_app, TwoSquare.hComp_app, Functor.whiskerLeft_app]
  exact IsIso.comp_isIso' (IsIso.comp_isIso' hg (Functor.map_isIso _ _))
    (((complexModulePushforwardComp f g).app _).isIso_hom)

end Langlands.Cohomology.ArtinComparison
