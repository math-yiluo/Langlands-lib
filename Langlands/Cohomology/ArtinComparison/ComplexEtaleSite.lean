import Langlands.AlgebraicGeometry.PointTopology.SchemePointFiniteLimits
import Langlands.AlgebraicGeometry.PointTopology.HenselianEtalePointProof
import Langlands.AlgebraicGeometry.PointTopology.CompleteHenselianValuedFieldProof
import Langlands.Topology.LocalHomeomorphSite
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
import Mathlib.CategoryTheory.Sites.CoverPreserving

/-! # The classical site functor on the small étale site over `ℂ` -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Cohomology.ArtinComparison

/-- The complex points of a complex scheme, with the classical topology. -/
abbrev complexPoints (X : Over (Spec (.of ℂ))) : TopCat :=
  (schemePointTopCatFunctor ℂ ℂ).obj X

variable (X : Over (Spec (.of ℂ)))

/-- View the small étale objects as maps of complex schemes, using the given map to `Spec ℂ`. -/
abbrev complexEtaleOver : X.left.Etale ⥤ Over X :=
  Scheme.Etale.forget X.left ⋙ (Over.iteratedSliceEquiv X).inverse

/-- Apply the complex-point functor to the schemes étale over `X`. -/
abbrev complexEtalePointMap : X.left.Etale ⥤ Over (complexPoints X) :=
  complexEtaleOver X ⋙ Over.post (schemePointTopCatFunctor ℂ ℂ)

private theorem complex_isHenselianValuedField : IsHenselianValuedField ℂ :=
  CompleteHenselian.isHenselianValuedField_of_rpow (RingHom.id ℂ) zero_lt_one le_rfl
    (fun z => by simp)

variable [LocallyOfFiniteType X.hom]

private theorem isLocalHomeomorph_complexEtalePointMap (Y : X.left.Etale) :
    IsLocalHomeomorph ((complexEtalePointMap X).obj Y).hom := by
  let Y' := (complexEtaleOver X).obj Y
  let f := Y'.hom
  have : Etale f.left := Y.prop
  have : LocallyOfFiniteType Y'.left.hom :=
    inferInstanceAs (LocallyOfFiniteType (Y.hom ≫ X.hom))
  exact henselianEtalePointLocalHomeomorph ℂ complex_isHenselianValuedField
    Y'.left X f

/-- Analytification of étale objects as local homeomorphisms of complex point spaces. -/
def classicalSiteMap : X.left.Etale ⥤ TopCat.LocalHomeomorphOver (complexPoints X) where
  obj Y := MorphismProperty.Over.mk ⊤ ((complexEtalePointMap X).obj Y).hom
    (isLocalHomeomorph_complexEtalePointMap X Y)
  map f := MorphismProperty.Over.homMk ((complexEtalePointMap X).map f).left
    (Over.w ((complexEtalePointMap X).map f))
  map_id Y := MorphismProperty.Over.Hom.ext
    (congrArg (fun h => h.left) ((complexEtalePointMap X).map_id Y))
  map_comp f g := MorphismProperty.Over.Hom.ext
    (congrArg (fun h => h.left) ((complexEtalePointMap X).map_comp f g))

instance : PreservesFiniteLimits (classicalSiteMap X) := by
  let G := MorphismProperty.Over.forget TopCat.isLocalHomeomorph ⊤ (complexPoints X)
  have : PreservesFiniteLimits ((classicalSiteMap X) ⋙ G) :=
    inferInstanceAs (PreservesFiniteLimits (complexEtalePointMap X))
  exact preservesFiniteLimits_of_reflects_of_preserves (classicalSiteMap X) G

/-- Covering sieves remain covering because geometric points lift along étale covers. -/
theorem classicalSiteMap_coverPreserving :
    CoverPreserving X.left.smallEtaleTopology
      (TopCat.LocalHomeomorphOver.topology (complexPoints X)) (classicalSiteMap X) where
  cover_preserve {U S} hS := by
    apply TopCat.LocalHomeomorphOver.mem_topology_iff.mpr
    intro x
    let x' : RingPoint ℂ ((complexEtaleOver X).obj U).left ℂ := x
    let s : Spec (.of ℂ) ⟶ X.left := x'.left ≫ U.hom
    let p := Scheme.pointSmallEtale s
    let z : p.fiber.obj U := Over.homMk x'.left rfl
    obtain ⟨V, f, hf, y, hy⟩ := p.jointly_surjective S hS z
    let y₀ : Over.mk s ⟶ (Scheme.Etale.forget X.left).obj V := y
    have hy₀ : y₀.left ≫ V.hom = s := Over.w y₀
    let y' : RingPoint ℂ ((complexEtaleOver X).obj V).left ℂ :=
      Over.homMk y₀.left ((Category.assoc y₀.left V.hom X.hom).symm.trans
        ((congrArg (fun m => m ≫ X.hom) hy₀).trans
          ((Category.assoc x'.left U.hom X.hom).trans (Over.w x'))))
    refine ⟨_, (classicalSiteMap X).map f, Sieve.image_mem_functorPushforward _ _ hf, y', ?_⟩
    apply RingPoint.ext
    exact congrArg (fun m : p.fiber.obj U => m.left) hy

instance : RepresentablyFlat (classicalSiteMap X) := flat_of_preservesFiniteLimits _

instance : (classicalSiteMap X).IsContinuous X.left.smallEtaleTopology
    (TopCat.LocalHomeomorphOver.topology (complexPoints X)) :=
  Functor.isContinuous_iff_coverPreserving.2 (classicalSiteMap_coverPreserving X)

end Langlands.Cohomology.ArtinComparison
