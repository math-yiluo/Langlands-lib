import Langlands.Cohomology.ArtinComparison.ComplexModuleAnalytification
import Mathlib.CategoryTheory.Adjunction.Mates

/-! # Module pullbacks and direct images on complex points -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace SheafOfModules
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Cohomology.ArtinComparison

variable {X Y : Over (Spec (.of ℂ))}

/-- The continuous map on the complex points induced by a scheme morphism. -/
abbrev complexPointMap (f : X ⟶ Y) : complexPoints X ⟶ complexPoints Y :=
  (schemePointTopCatFunctor ℂ ℂ).map f

/-- A complex point of the source and its image lie over the corresponding scheme points. -/
theorem complexPointToScheme_naturality (f : X ⟶ Y) :
    complexPointMap f ≫ complexPointToScheme Y = complexPointToScheme X ≫ f.left.base := by
  ext x
  let p : RingPoint ℂ X ℂ := x
  change ((rationalPointEquiv ℂ Y).symm (p ≫ f)).left (IsLocalRing.closedPoint ℂ) =
    f.left (((rationalPointEquiv ℂ X).symm p).left (IsLocalRing.closedPoint ℂ))
  erw [rationalPointEquiv_symm_left, rationalPointEquiv_symm_left]
  rfl

/-- Pullback of scalar holomorphic functions along the continuous map on complex points. -/
def complexHolomorphicSectionsPullback (f : X ⟶ Y) (V : Opens (complexPoints Y)) :
    complexHolomorphicSections Y V →ₐ[ℂ]
      complexHolomorphicSections X ((Opens.map (complexPointMap f)).obj V) where
  toFun a := ⟨fun x ↦ a.1 ⟨complexPointMap f x.1, x.2⟩, by
    intro x
    obtain ⟨g, hg, he⟩ := a.2 ⟨complexPointMap f x.1, x.2⟩
    exact ⟨g ∘ complexPointMap f, hg.pullback f,
      (complexPointMap f).hom.continuous.continuousAt he⟩⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

/-- The map of holomorphic scalar sheaves corresponding to a morphism of complex schemes. -/
def complexHolomorphicRingMap (f : X ⟶ Y) : complexHolomorphicRings Y ⟶
    (TopCat.Sheaf.pushforward RingCat (complexPointMap f)).obj (complexHolomorphicRings X) where
  hom :=
    { app := fun V ↦ RingCat.ofHom (complexHolomorphicSectionsPullback f V.unop).toRingHom
      naturality := fun _ _ _ ↦ rfl }

/-- Direct image of sheaves of holomorphic modules along the map on complex points. -/
def complexModulePushforward (f : X ⟶ Y) :
    SheafOfModules.{0} (complexHolomorphicRings X) ⥤
      SheafOfModules.{0} (complexHolomorphicRings Y) :=
  SheafOfModules.pushforward.{0} (F := Opens.map (complexPointMap f))
    (J := Opens.grothendieckTopology (complexPoints Y))
    (K := Opens.grothendieckTopology (complexPoints X)) (complexHolomorphicRingMap f)

set_option backward.isDefEq.respectTransparency.types false in
/-- Inverse image of sheaves of holomorphic modules along the map on complex points. -/
def complexModulePullback (f : X ⟶ Y) :
    SheafOfModules.{0} (complexHolomorphicRings Y) ⥤
      SheafOfModules.{0} (complexHolomorphicRings X) :=
  SheafOfModules.pullback.{0} (F := Opens.map (complexPointMap f))
    (J := Opens.grothendieckTopology (complexPoints Y))
    (K := Opens.grothendieckTopology (complexPoints X)) (complexHolomorphicRingMap f)

set_option backward.isDefEq.respectTransparency.types false in
/-- Inverse image of holomorphic modules is left adjoint to their direct image. -/
def complexModulePullbackPushforwardAdjunction (f : X ⟶ Y) :
    complexModulePullback f ⊣ complexModulePushforward f :=
  SheafOfModules.pullbackPushforwardAdjunction.{0} (F := Opens.map (complexPointMap f))
    (J := Opens.grothendieckTopology (complexPoints Y))
    (K := Opens.grothendieckTopology (complexPoints X)) (complexHolomorphicRingMap f)

/-- Direct image along the map from complex points to scheme points, right adjoint to
analytification of modules. -/
def complexModuleAnalytificationRightAdjoint (X : Over (Spec (.of ℂ))) :
    SheafOfModules.{0} (complexHolomorphicRings X) ⥤ X.left.Modules :=
  SheafOfModules.pushforward.{0} (F := Opens.map (complexPointToScheme X))
    (J := Opens.grothendieckTopology X.left.toTopCat)
    (K := Opens.grothendieckTopology (complexPoints X)) (complexAnalytificationRingMap X)

set_option backward.isDefEq.respectTransparency.types false in
/-- The adjunction defining analytification of modules. -/
def complexModuleAnalytificationAdjunction (X : Over (Spec (.of ℂ))) :
    complexModuleAnalytification X ⊣ complexModuleAnalytificationRightAdjoint X :=
  SheafOfModules.pullbackPushforwardAdjunction.{0} (F := Opens.map (complexPointToScheme X))
    (J := Opens.grothendieckTopology X.left.toTopCat)
    (K := Opens.grothendieckTopology (complexPoints X)) (complexAnalytificationRingMap X)

private def complexPointPreimageIso (f : X ⟶ Y) :
    Opens.map f.left.base ⋙ Opens.map (complexPointToScheme X) ≅
      Opens.map (complexPointToScheme Y) ⋙ Opens.map (complexPointMap f) :=
  NatIso.ofComponents (fun U ↦ eqToIso (by
    ext x
    change (f.left (complexPointToScheme X x) ∈ U) ↔
      (complexPointToScheme Y (complexPointMap f x) ∈ U)
    exact Iff.of_eq (congrArg (fun q : complexPoints X ⟶ Y.left.toTopCat ↦ q x ∈ U)
      (complexPointToScheme_naturality f).symm)))

set_option backward.isDefEq.respectTransparency false in
private def complexModuleDirectImageSquare (f : X ⟶ Y) :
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
    SheafOfModules.pushforwardCongr₂ _ (complexPointPreimageIso f) ?_ ≪≫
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

/-- The degree-zero comparison map `(f_* F)ᵃⁿ ⟶ fᵃⁿ_* (Fᵃⁿ)`, obtained by adjunction
from composition of direct images in the scalar analytification square. -/
def complexModuleDirectImageComparison (f : X ⟶ Y) :
    Scheme.Modules.pushforward f.left ⋙ complexModuleAnalytification Y ⟶
      complexModuleAnalytification X ⋙ complexModulePushforward f :=
  (mateEquiv (complexModuleAnalytificationAdjunction X)
    (complexModuleAnalytificationAdjunction Y)).symm (complexModuleDirectImageSquare f).hom

/-- Analytification commutes with inverse image of modules. -/
def complexModulePullbackAnalytificationIso (f : X ⟶ Y) :
    Scheme.Modules.pullback f.left ⋙ complexModuleAnalytification X ≅
      complexModuleAnalytification Y ⋙ complexModulePullback f :=
  (conjugateIsoEquiv
    ((complexModuleAnalytificationAdjunction Y).comp
      (complexModulePullbackPushforwardAdjunction f))
    ((Scheme.Modules.pullbackPushforwardAdjunction f.left).comp
      (complexModuleAnalytificationAdjunction X))).symm (complexModuleDirectImageSquare f).symm

end Langlands.Cohomology.ArtinComparison
