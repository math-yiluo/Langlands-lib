import Langlands.Cohomology.EtaleFiniteness.ProperStatement
import Langlands.Geometry.EtaleSlice
import Langlands.Geometry.EtaleInverseImageRestriction
import Langlands.Geometry.EtaleInverseImageConstant
import Langlands.Geometry.EtaleConstantPullback
import Langlands.Geometry.EtaleImageFunctoriality

/-!
# Finite locally constant étale sheaves: slices and inverse images

Two closure properties of `IsFiniteLocallyConstantEtaleSheaf`: a sheaf whose
restriction to the slice site over a surjective étale object is isomorphic to
the restriction of a constant sheaf with finite value is finite locally
constant, and the constructed inverse image along any morphism of schemes
preserves finite local constancy.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.Geometry

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Cohomology

section Slice

variable {X : Scheme.{u}} (V : X.Etale) (A : Type*) [Category A]

/-- Restriction to the slice site over an étale object `V`, followed by the
identification of slice sheaves with sheaves on the small étale site of
`V.left`, is restriction along the structure map of `V`: an étale
`V.left`-scheme `W` is the slice object `W ⟶ V.left ⟶ X`, and both functors
evaluate a sheaf on `X` at the composite `W ⟶ X`. -/
def overPullbackSliceRestrictionIso :
    haveI : Etale V.hom := V.prop
    X.smallEtaleTopology.overPullback A V ⋙
        ((EtaleSlice.siteEquivalence V).sheafCongr (X.smallEtaleTopology.over V)
          V.left.smallEtaleTopology A).functor ≅
      EtalePullback.restriction V.hom A :=
  haveI : Etale V.hom := V.prop
  NatIso.ofComponents (fun T => ObjectProperty.isoMk _ (Iso.refl _)) (fun {T T'} φ => by
    apply Sheaf.hom_ext
    ext W
    dsimp
    erw [Category.comp_id, Category.id_comp]
    rfl)

end Slice

section ModuleSheaves

variable {X : Scheme.{u}} {R : Type u} [CommRing R]

/-- A module sheaf whose restriction to the slice site over a surjective étale
object `V` is isomorphic to the restriction of the constant sheaf with a
finite value is finite locally constant: the single object `V` is the cover. -/
theorem isFiniteLocallyConstantEtaleSheaf_of_overPullbackIso
    {T : EtaleDerivedSections.ModuleSheaf X R} (V : X.Etale)
    (hV : Function.Surjective V.hom.base) (M : ModuleCat.{u} R) [Finite M]
    (α : (X.smallEtaleTopology.overPullback (ModuleCat.{u} R) V).obj T ≅
      (X.smallEtaleTopology.overPullback (ModuleCat.{u} R) V).obj
        ((constantSheaf X.smallEtaleTopology (ModuleCat.{u} R)).obj M)) :
    IsFiniteLocallyConstantEtaleSheaf T := by
  have : Etale V.hom := V.prop
  intro x
  obtain ⟨v, rfl⟩ := hV x
  refine ⟨V, M, ⟨v, rfl⟩, inferInstance, ⟨?_⟩⟩
  let Φ := ((EtaleSlice.siteEquivalence V).sheafCongr (X.smallEtaleTopology.over V)
    V.left.smallEtaleTopology (ModuleCat.{u} R)).functor
  exact (overPullbackSliceRestrictionIso V (ModuleCat.{u} R)).symm.app T ≪≫
    Φ.mapIso α ≪≫
    (overPullbackSliceRestrictionIso V (ModuleCat.{u} R)).app
      ((constantSheaf X.smallEtaleTopology (ModuleCat.{u} R)).obj M) ≪≫
    (EtalePullback.constantPullbackIso V.hom (ModuleCat.{u} R)).app M

/-- The constructed inverse image along any morphism of schemes preserves finite
local constancy. Over a point `z` of `Z`, base change the étale object `U`
trivializing the sheaf near `f z` along `f`; the base-changed object is étale
over `Z`, covers `z`, and the inverse image restricted to it is the inverse image
of the constant sheaf along the first projection, which is constant. -/
theorem IsFiniteLocallyConstantEtaleSheaf.inverseImage {Z : Scheme.{u}} (f : Z ⟶ X)
    {T : EtaleDerivedSections.ModuleSheaf X R} (hT : IsFiniteLocallyConstantEtaleSheaf T) :
    IsFiniteLocallyConstantEtaleSheaf ((EtaleInverseImage.inverseImage f R).obj T) := by
  intro z
  obtain ⟨U, M, ⟨u, hu⟩, hM, ⟨e⟩⟩ := hT (f.base z)
  have : Etale U.hom := U.prop
  obtain ⟨w, -, hw⟩ := Scheme.Pullback.exists_preimage_pullback u z hu
  refine ⟨Scheme.Etale.mk (pullback.snd U.hom f), M, ⟨w, hw⟩, hM, ⟨?_⟩⟩
  exact (EtaleInverseImage.inverseImageIsoRestriction (pullback.snd U.hom f) R).symm.app _ ≪≫
    (EtaleInverseImage.inverseImageComp R f (pullback.snd U.hom f)).app T ≪≫
    (EtaleInverseImage.inverseImageCongr R (pullback.condition (f := U.hom) (g := f)).symm).app
      T ≪≫
    (EtaleInverseImage.inverseImageComp R U.hom (pullback.fst U.hom f)).symm.app T ≪≫
    (EtaleInverseImage.inverseImage (pullback.fst U.hom f) R).mapIso
      ((EtaleInverseImage.inverseImageIsoRestriction U.hom R).app T ≪≫ e) ≪≫
    (EtaleInverseImage.inverseImageConstantIso (pullback.fst U.hom f) R).app M

end ModuleSheaves

end Langlands.Cohomology
