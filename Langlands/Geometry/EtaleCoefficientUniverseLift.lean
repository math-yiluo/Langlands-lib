import Langlands.Geometry.EtaleInverseImage
import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.CategoryTheory.Sites.EpiMono
import WeilConjectures.AlgebraicGeometry.EtaleULiftInjective
import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.Coinduce
import WeilConjectures.SixFunctors.Etale.UpperLowerStar.Defs

/-!
# Lifting the coefficient universe of étale sheaves of modules
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite

set_option autoImplicit false

namespace Langlands.Geometry.EtaleCoefficientUniverseLift

variable (R : Type u) [CommRing R]

/-- The ring `ULift R` in the universe `u + 1`. -/
abbrev LiftRing : Type (u + 1) := ULift.{u + 1} R

/-- The coefficient lift `ModuleCat.{u} R ⥤ ModuleCat.{u + 1} (ULift R)`: a module `M` is sent
to `ULift M`, on which `ULift R` acts through `R`. -/
abbrev coefficientLift : ModuleCat.{u} R ⥤ ModuleCat.{u + 1} (LiftRing R) :=
  ModuleCat.uliftFunctor.{u + 1} R ⋙
    ModuleCat.restrictScalars.{u + 1} (ULift.ringEquiv : LiftRing R ≃+* R).toRingHom

/-- The underlying type of the coefficient lift is the universe lift of the underlying type. -/
def coefficientLiftForgetIso :
    CategoryTheory.forget (ModuleCat.{u} R) ⋙ CategoryTheory.uliftFunctor.{u + 1, u} ≅
      coefficientLift R ⋙ CategoryTheory.forget (ModuleCat.{u + 1} (LiftRing R)) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

/-- Restriction of scalars along `ULift R ≃+* R` is an equivalence. -/
abbrev restrictScalarsLiftEquivalence : ModuleCat.{u + 1} R ≌ ModuleCat.{u + 1} (LiftRing R) :=
  ModuleCat.restrictScalarsEquivalenceOfRingEquiv (ULift.ringEquiv : LiftRing R ≃+* R)

instance coefficientLift_preservesFiniteLimits : PreservesFiniteLimits (coefficientLift R) := by
  have : PreservesLimitsOfSize.{0, 0}
      (ModuleCat.restrictScalars.{u + 1} (ULift.ringEquiv : LiftRing R ≃+* R).toRingHom) :=
    (restrictScalarsLiftEquivalence R).symm.toAdjunction.rightAdjoint_preservesLimits
  have : PreservesFiniteLimits
      (ModuleCat.restrictScalars.{u + 1} (ULift.ringEquiv : LiftRing R ≃+* R).toRingHom) :=
    PreservesLimitsOfSize.preservesFiniteLimits _
  exact comp_preservesFiniteLimits _ _

instance coefficientLift_preservesFiniteColimits :
    PreservesFiniteColimits (coefficientLift R) := by
  have : PreservesColimitsOfSize.{0, 0}
      (ModuleCat.restrictScalars.{u + 1} (ULift.ringEquiv : LiftRing R ≃+* R).toRingHom) :=
    (restrictScalarsLiftEquivalence R).toAdjunction.leftAdjoint_preservesColimits
  have : PreservesFiniteColimits
      (ModuleCat.restrictScalars.{u + 1} (ULift.ringEquiv : LiftRing R ≃+* R).toRingHom) :=
    PreservesColimitsOfSize.preservesFiniteColimits _
  exact comp_preservesFiniteColimits _ _

section Site

variable {C : Type (u + 1)} [Category.{u} C] (J : GrothendieckTopology C)

/-- The coefficient lift of a sheaf of `R`-modules on a site with morphisms in `Type u` is a
sheaf: on underlying types it is the universe lift, which preserves the relevant limits, and the
forgetful functor of `ModuleCat.{u + 1}` reflects them. -/
theorem isSheaf_comp_coefficientLift (P : Cᵒᵖ ⥤ ModuleCat.{u} R) (hP : Presheaf.IsSheaf J P) :
    Presheaf.IsSheaf J (P ⋙ coefficientLift R) := by
  have : PreservesLimitsOfSize.{u, u + 1} CategoryTheory.uliftFunctor.{u + 1, u} :=
    inferInstance
  have : J.HasSheafCompose CategoryTheory.uliftFunctor.{u + 1, u} :=
    hasSheafCompose_of_preservesLimitsOfSize J
  have : HasLimitsOfSize.{u, u + 1} (ModuleCat.{u + 1} (LiftRing R)) :=
    ModuleCat.hasLimitsOfSize.{u, u + 1, u + 1}
  have : ReflectsLimitsOfSize.{u, u + 1}
      (CategoryTheory.forget (ModuleCat.{u + 1} (LiftRing R))) :=
    reflectsLimits_of_reflectsIsomorphisms
  apply Presheaf.isSheaf_of_isSheaf_comp J (P ⋙ coefficientLift R)
    (CategoryTheory.forget (ModuleCat.{u + 1} (LiftRing R)))
  have h₁ := ((sheafCompose J CategoryTheory.uliftFunctor.{u + 1, u}).obj
    ((sheafCompose J (CategoryTheory.forget (ModuleCat.{u} R))).obj ⟨P, hP⟩)).property
  exact (Presheaf.isSheaf_of_iso_iff
    (Functor.isoWhiskerLeft P (coefficientLiftForgetIso R))).mp h₁

instance hasSheafCompose_coefficientLift : J.HasSheafCompose (coefficientLift R) :=
  ⟨fun P hP => isSheaf_comp_coefficientLift R J P hP⟩

end Site

variable (X : Scheme.{u})

/-- The lift of étale sheaves of `R`-modules on `X` to étale sheaves of `ULift R`-modules in the
universe `u + 1`, applying `coefficientLift` to every section module. -/
abbrev sheafLift :
    Sheaf X.smallEtaleTopology (ModuleCat.{u} R) ⥤
      Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} (LiftRing R)) :=
  sheafCompose X.smallEtaleTopology (coefficientLift R)

/-- The underlying presheaf of the lift is the lift of the underlying presheaf. -/
def sheafLiftCompSheafToPresheafIso :
    sheafLift R X ⋙ sheafToPresheaf _ _ ≅
      sheafToPresheaf _ _ ⋙ (Functor.whiskeringRight _ _ _).obj (coefficientLift R) :=
  Iso.refl _

instance : (sheafLift R X).Additive where
  map_add {G H f g} := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    exact (coefficientLift R).map_add (f := f.hom.app U) (g := g.hom.app U)

instance : (sheafLift R X ⋙ sheafToPresheaf _ _).Faithful :=
  inferInstanceAs (sheafToPresheaf _ _ ⋙ (Functor.whiskeringRight _ _ _).obj
    (coefficientLift R)).Faithful

instance : (sheafLift R X ⋙ sheafToPresheaf _ _).Full :=
  inferInstanceAs (sheafToPresheaf _ _ ⋙ (Functor.whiskeringRight _ _ _).obj
    (coefficientLift R)).Full

instance : (sheafLift R X).Faithful := Functor.Faithful.of_comp _ (sheafToPresheaf _ _)

instance : (sheafLift R X).Full := Functor.Full.of_comp_faithful _ (sheafToPresheaf _ _)

instance : PreservesFiniteLimits (sheafLift R X) where
  preservesFiniteLimits J _ _ := by
    have : PreservesLimitsOfShape J (coefficientLift R) :=
      (coefficientLift_preservesFiniteLimits R).preservesFiniteLimits J
    have : PreservesLimitsOfShape J (sheafLift R X ⋙ sheafToPresheaf _ _) :=
      inferInstanceAs (PreservesLimitsOfShape J (sheafToPresheaf _ _ ⋙
        (Functor.whiskeringRight _ _ _).obj (coefficientLift R)))
    exact preservesLimitsOfShape_of_reflects_of_preserves (sheafLift R X) (sheafToPresheaf _ _)

instance : (sheafLift R X).PreservesEpimorphisms where
  preserves {A B} f hf := by
    have : Sheaf.IsLocallySurjective f :=
      (Sheaf.isLocallySurjective_iff_epi' (ModuleCat.{u} R) f).mpr hf
    have : Sheaf.IsLocallySurjective ((sheafLift R X).map f) := by
      constructor
      intro U s
      have h := Presheaf.imageSieve_mem X.smallEtaleTopology f.hom s.down
      convert h using 1
      ext V g
      constructor
      · rintro ⟨t, ht⟩
        exact ⟨t.down, congrArg ULift.down ht⟩
      · rintro ⟨t, ht⟩
        exact ⟨ULift.up t, congrArg ULift.up ht⟩
    exact (Sheaf.isLocallySurjective_iff_epi' (ModuleCat.{u + 1} (LiftRing R)) _).mp this

instance : (sheafLift R X).PreservesHomology :=
  Functor.preservesHomology_of_preservesEpis_and_kernels _

instance : PreservesFiniteColimits (sheafLift R X) :=
  Functor.preservesFiniteColimits_of_preservesHomology _

end Langlands.Geometry.EtaleCoefficientUniverseLift
