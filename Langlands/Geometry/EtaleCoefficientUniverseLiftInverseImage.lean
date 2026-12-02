import Langlands.Geometry.EtaleCoefficientUniverseLift
import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
import Mathlib.CategoryTheory.Sites.PreservesSheafification
import Mathlib.CategoryTheory.Sites.LocallyBijective

/-!
# The coefficient universe lift commutes with inverse image
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open scoped AlgebraicGeometry.Etale

set_option autoImplicit false

namespace Langlands.Geometry.EtaleCoefficientUniverseLift

variable (R : Type u) [CommRing R]

/-- The underlying abelian group of the coefficient lift is the universe lift of the underlying
abelian group. -/
def coefficientLiftForget₂Iso :
    forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u} ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u} ≅
      coefficientLift R ⋙ forget₂ (ModuleCat.{u + 1} (LiftRing R)) AddCommGrpCat.{u + 1} :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

/-- The coefficient lift preserves colimits indexed by categories with morphisms and objects in
`Type u`: so does the universe lift of abelian groups, and forgetting module structures preserves
and reflects them. -/
theorem coefficientLift_preservesColimitsOfSize :
    PreservesColimitsOfSize.{u, u} (coefficientLift R) := by
  have : PreservesColimitsOfSize.{u, u} (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}) :=
    (ModuleCat.forget₂CoinduceAdj R).leftAdjoint_preservesColimits
  have : PreservesColimitsOfSize.{u, u}
      (forget₂ (ModuleCat.{u + 1} (LiftRing R)) AddCommGrpCat.{u + 1}) :=
    (ModuleCat.forget₂CoinduceAdj (LiftRing R)).leftAdjoint_preservesColimits
  have : PreservesColimitsOfSize.{u, u}
      (coefficientLift R ⋙ forget₂ (ModuleCat.{u + 1} (LiftRing R)) AddCommGrpCat.{u + 1}) :=
    preservesColimits_of_natIso (coefficientLiftForget₂Iso R)
  have : ReflectsColimitsOfSize.{u, u}
      (forget₂ (ModuleCat.{u + 1} (LiftRing R)) AddCommGrpCat.{u + 1}) :=
    ⟨fun {_} _ => inferInstance⟩
  exact preservesColimits_of_reflects_of_preserves _
    (forget₂ (ModuleCat.{u + 1} (LiftRing R)) AddCommGrpCat.{u + 1})

/-- The coefficient lift preserves colimits indexed by essentially `u`-small categories. -/
theorem coefficientLift_preservesColimitsOfShape_of_essentiallySmall (K : Type*) [Category* K]
    [EssentiallySmall.{u} K] : PreservesColimitsOfShape K (coefficientLift R) := by
  have := coefficientLift_preservesColimitsOfSize R
  exact preservesColimitsOfShape_of_equiv (equivSmallModel.{u} K).symm _

variable (X : Scheme.{u})

/-- The coefficient lift preserves sheafification on the small étale site: it preserves locally
injective and locally surjective morphisms of presheaves. -/
instance preservesSheafification_coefficientLift :
    X.smallEtaleTopology.PreservesSheafification (coefficientLift R) where
  le {P Q} f hf := by
    obtain ⟨h₁, h₂⟩ := (GrothendieckTopology.W_iff_isLocallyBijective _ f).1 hf
    refine (GrothendieckTopology.W_iff_isLocallyBijective _ _).2 ⟨⟨fun {U} x y h => ?_⟩, ⟨fun {U} s => ?_⟩⟩
    · have := Presheaf.equalizerSieve_mem X.smallEtaleTopology f x.down y.down
        (congrArg ULift.down h)
      convert this using 1
      ext V g
      exact ⟨fun hg => congrArg ULift.down hg, fun hg => congrArg ULift.up hg⟩
    · have := Presheaf.imageSieve_mem X.smallEtaleTopology f s.down
      convert this using 1
      ext V g
      constructor
      · rintro ⟨t, ht⟩
        exact ⟨t.down, congrArg ULift.down ht⟩
      · rintro ⟨t, ht⟩
        exact ⟨ULift.up t, congrArg ULift.up ht⟩

section InverseImage

open EtaleInverseImage

variable {X Z : Scheme.{u}} (f : Z ⟶ X)

instance affineSiteMap_hasPointwiseLeftKanExtension_lift
    (F : X.AffineEtaleᵒᵖ ⥤ ModuleCat.{u + 1} (LiftRing R)) :
    (affineSiteMap f).op.HasPointwiseLeftKanExtension F := by
  intro V
  have : HasColimitsOfShape (CostructuredArrow (affineSiteMap f).op V)
      (ModuleCat.{u + 1} (LiftRing R)) :=
    HasColimitsOfShape.of_essentiallySmall.{u, u}
      (ModuleCat.{u + 1} (LiftRing R)) (CostructuredArrow (affineSiteMap f).op V)
  infer_instance

instance coefficientLift_preservesLeftKanExtensions :
    (coefficientLift R).PreservesLeftKanExtensions (affineSiteMap f).op := fun F => by
  have : ∀ V : Z.Etaleᵒᵖ, PreservesColimitsOfShape (CostructuredArrow (affineSiteMap f).op V)
      (coefficientLift R) := fun V =>
    coefficientLift_preservesColimitsOfShape_of_essentiallySmall R _
  infer_instance

instance hasLimitsOfShape_structuredArrow_affineEtaleSpec (X : Scheme.{u}) (V : X.Etaleᵒᵖ) :
    HasLimitsOfShape (StructuredArrow V (Scheme.AffineEtale.Spec X).op)
      (ModuleCat.{u + 1} (LiftRing R)) := by
  have : HasLimitsOfSize.{u, u + 1} (ModuleCat.{u + 1} (LiftRing R)) :=
    ModuleCat.hasLimitsOfSize.{u, u + 1, u + 1}
  infer_instance

/-- Sheaves of `ULift R`-modules on the affine étale site and on the small étale site of `X`
are equivalent: the affine étale site is a dense subsite. -/
abbrev affineSheafEquivLift (X : Scheme.{u}) :
    Sheaf (Scheme.AffineEtale.topology X) (ModuleCat.{u + 1} (LiftRing R)) ≌
      Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} (LiftRing R)) :=
  Functor.IsDenseSubsite.sheafEquiv (Scheme.AffineEtale.topology X) X.smallEtaleTopology
    (Scheme.AffineEtale.Spec X) (ModuleCat.{u + 1} (LiftRing R))

/-- The inverse image along `f` on sheaves of `ULift R`-modules in the universe `u + 1`, computed
as the Library's `EtaleInverseImage.inverseImage`: restriction to the affine étale site, left Kan
extension along base change and sheafification. -/
def liftInverseImage :
    Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} (LiftRing R)) ⥤
      Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} (LiftRing R)) :=
  (affineSheafEquivLift R X).inverse ⋙
    Functor.sheafPullbackConstruction.sheafPullback (affineSiteMap f)
      (ModuleCat.{u + 1} (LiftRing R)) (Scheme.AffineEtale.topology X) Z.smallEtaleTopology

/-- Pushforward to the affine site of `X` after the direct image is the pushforward along
base change on the affine site. -/
def liftDirectImageFromAffineIso :
    (affineSiteMap f).sheafPushforwardContinuous (ModuleCat.{u + 1} (LiftRing R))
        (Scheme.AffineEtale.topology X) Z.smallEtaleTopology ⋙
      (affineSheafEquivLift R X).functor ≅
    (f)_*[ModuleCat.{u + 1} (LiftRing R)] :=
  Functor.isoWhiskerRight (Iso.refl ((f)_*[ModuleCat.{u + 1} (LiftRing R)] ⋙
      (affineSheafEquivLift R X).inverse) :
    (affineSiteMap f).sheafPushforwardContinuous (ModuleCat.{u + 1} (LiftRing R))
        (Scheme.AffineEtale.topology X) Z.smallEtaleTopology ≅ _) _ ≪≫
  Functor.associator ((f)_*[ModuleCat.{u + 1} (LiftRing R)])
      (affineSheafEquivLift R X).inverse
      (affineSheafEquivLift R X).functor ≪≫
    Functor.isoWhiskerLeft ((f)_*[ModuleCat.{u + 1} (LiftRing R)])
      (affineSheafEquivLift R X).counitIso ≪≫
    ((f)_*[ModuleCat.{u + 1} (LiftRing R)]).rightUnitor

/-- The adjunction `liftInverseImage f ⊣ directImage f`. -/
def liftInverseImageAdjunction :
    liftInverseImage R f ⊣ (f)_*[ModuleCat.{u + 1} (LiftRing R)] :=
  (((affineSheafEquivLift R X).symm.toAdjunction).comp
    (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (affineSiteMap f)
      (ModuleCat.{u + 1} (LiftRing R)) (Scheme.AffineEtale.topology X)
        Z.smallEtaleTopology)).ofNatIsoRight (liftDirectImageFromAffineIso R f)

/-- The inverse image computed through the affine site is the pullback `f^*` of
weil-conjectures: both are left adjoint to the direct image. -/
def liftInverseImageIsoUpperStar :
    liftInverseImage R f ≅ (f)^*[ModuleCat.{u + 1} (LiftRing R)] :=
  (liftInverseImageAdjunction R f).leftAdjointUniq
    (Etale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} (LiftRing R)) f)

/-- **The coefficient lift commutes with inverse image.** For `f : Z ⟶ X`, lifting the inverse
image of a sheaf of `R`-modules is the inverse image of its lift, computed through the affine
étale site: restriction to the affine site commutes with the lift on the nose, left Kan extension
commutes with it because the lift preserves the indexing colimits, and sheafification commutes
with it because the lift preserves local bijectivity. -/
def inverseImageLiftIso :
    inverseImage f R ⋙ sheafLift R Z ≅ sheafLift R X ⋙ liftInverseImage R f :=
  Functor.isoWhiskerLeft ((Scheme.AffineEtale.sheafEquiv X (ModuleCat.{u} R)).inverse ⋙
      sheafToPresheaf _ _ ⋙ (affineSiteMap f).op.lan)
      (sheafComposeNatIso Z.smallEtaleTopology (coefficientLift R)
        (sheafificationAdjunction _ _) (sheafificationAdjunction _ _)).symm ≪≫
    Functor.isoWhiskerLeft ((Scheme.AffineEtale.sheafEquiv X (ModuleCat.{u} R)).inverse ⋙
      sheafToPresheaf _ _)
      (Functor.isoWhiskerRight (Functor.lanCompIsoOfPreserves (coefficientLift R)
        (affineSiteMap f).op) (presheafToSheaf _ _))

/-- The coefficient lift commutes with inverse image: the Library's inverse image on the small
étale sites in the universe `u` and the pullback of weil-conjectures in the universe `u + 1`. -/
def inverseImageLiftUpperStarIso :
    inverseImage f R ⋙ sheafLift R Z ≅
      sheafLift R X ⋙ (f)^*[ModuleCat.{u + 1} (LiftRing R)] :=
  inverseImageLiftIso R f ≪≫ Functor.isoWhiskerLeft (sheafLift R X)
    (liftInverseImageIsoUpperStar R f)

end InverseImage

end Langlands.Geometry.EtaleCoefficientUniverseLift
