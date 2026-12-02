import Langlands.Cohomology.EtaleBaseChangeFiniteLevel.SectionsStatement
import Mathlib.RingTheory.Etale.Field
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Connected
import WeilConjectures.AlgebraicGeometry.IntermediateFieldLimit

noncomputable section

namespace Langlands.Cohomology.EtaleBaseChangeFiniteLevel

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.FiniteIntermediateField

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

universe u

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))

private lemma specMap_algebraMap {E F : FiniteIntermediateField K L} (h : E ≤ F) :
    specMap h ≫ Spec.algebraMap K E.1 = Spec.algebraMap K F.1 := by
  rw [Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp]
  rfl

private def finiteLevelTransition {E F : FiniteIntermediateField K L} (h : E ≤ F) :
    levelScheme f F.1 ⟶ levelScheme f E.1 :=
  pullback.lift (pullback.fst f (Spec.algebraMap K F.1))
    (pullback.snd f (Spec.algebraMap K F.1) ≫ specMap h)
    (by rw [Category.assoc, specMap_algebraMap, pullback.condition])

@[reassoc (attr := simp)]
private lemma finiteLevelTransition_fst {E F : FiniteIntermediateField K L} (h : E ≤ F) :
    finiteLevelTransition f h ≫ levelProjection f E.1 = levelProjection f F.1 :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
private lemma finiteLevelTransition_snd {E F : FiniteIntermediateField K L} (h : E ≤ F) :
    finiteLevelTransition f h ≫ pullback.snd f (Spec.algebraMap K E.1) =
      pullback.snd f (Spec.algebraMap K F.1) ≫ specMap h :=
  pullback.lift_snd _ _ _

private lemma isPullback_finiteLevelTransition {E F : FiniteIntermediateField K L} (h : E ≤ F) :
    IsPullback (finiteLevelTransition f h) (pullback.snd f (Spec.algebraMap K F.1))
      (pullback.snd f (Spec.algebraMap K E.1)) (specMap h) := by
  refine IsPullback.of_right ?_ (finiteLevelTransition_snd f h) (IsPullback.of_hasPullback f _)
  rw [finiteLevelTransition_fst, specMap_algebraMap]
  exact (IsPullback.of_hasPullback f _)

instance finiteLevelProjection_etale [Algebra.IsSeparable K L] (E : FiniteIntermediateField K L) :
    Etale (levelProjection f E.1) := by
  let : FiniteDimensional K E.1 := E.2
  have : Etale (Spec.algebraMap K E.1) := by
    rw [Spec.algebraMap, HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.etale_algebraMap.mpr
      ⟨Algebra.FormallyEtale.of_isSeparable K E.1,
        Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  exact MorphismProperty.pullback_fst f _ ‹_›

/-- The finite base changes as a cofiltered diagram of étale objects over `X`. -/
def finiteLevelEtaleDiagram [Algebra.IsSeparable K L] :
    (FiniteIntermediateField K L)ᵒᵖ ⥤ X.Etale where
  obj E := Scheme.Etale.mk (levelProjection f E.unop.1)
  map a := MorphismProperty.Over.homMk (finiteLevelTransition f (leOfHom a.unop))
    (finiteLevelTransition_fst f (leOfHom a.unop))
  map_id E := by
    apply MorphismProperty.Over.Hom.ext
    change finiteLevelTransition f (leOfHom (𝟙 E).unop) = 𝟙 (levelScheme f E.unop.1)
    apply pullback.hom_ext
    · simp only [finiteLevelTransition_fst, Category.id_comp]
    · rw [finiteLevelTransition_snd, Category.id_comp]
      have eq := (specDiagram K L).map_id E
      change specMap (leOfHom (𝟙 E).unop) = 𝟙 _ at eq
      rw [eq, Category.comp_id]
  map_comp a b := by
    apply MorphismProperty.Over.Hom.ext
    change finiteLevelTransition f (leOfHom (a ≫ b).unop) =
      finiteLevelTransition f (leOfHom a.unop) ≫ finiteLevelTransition f (leOfHom b.unop)
    apply pullback.hom_ext
    · simp only [Category.assoc, finiteLevelTransition_fst]
    · simp only [Category.assoc, finiteLevelTransition_snd, finiteLevelTransition_snd_assoc]
      have eq := (specDiagram K L).map_comp a b
      change specMap (leOfHom (a ≫ b).unop) = specMap (leOfHom a.unop) ≫ specMap (leOfHom b.unop) at eq
      rw [eq]

abbrev finiteLevelSchemeDiagram [Algebra.IsSeparable K L] :
    (FiniteIntermediateField K L)ᵒᵖ ⥤ Scheme.{u} :=
  finiteLevelEtaleDiagram (L := L) f ⋙ Scheme.Etale.forget X ⋙ CategoryTheory.Over.forget X

/-- The projections from the base change to `L` form a cone over the finite levels. -/
def finiteLevelSchemeCone [Algebra.IsSeparable K L] :
    Cone (finiteLevelSchemeDiagram (L := L) f) where
  pt := geometricScheme (L := L) f
  π :=
    { app E := levelMap f E.unop.1
      naturality E F a := by
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp]
        change levelMap f F.unop.1 = levelMap f E.unop.1 ≫ finiteLevelTransition f (leOfHom a.unop)
        apply pullback.hom_ext
        · simp only [levelMap_levelProjection, Category.assoc, finiteLevelTransition_fst]
        · simp only [Category.assoc, finiteLevelTransition_snd, levelMap_snd,
            levelMap_snd_assoc]
          congr 1
          exact (specCone_π_app_specMap K L (leOfHom a.unop)).symm }

private def finiteLevelToSpec [Algebra.IsSeparable K L] :
    finiteLevelSchemeDiagram (L := L) f ⟶ specDiagram K L where
  app E := pullback.snd f (Spec.algebraMap K E.unop.1)
  naturality _ _ a := finiteLevelTransition_snd f (leOfHom a.unop)

/-- Base change of the cofiltered limit of the spectra of the finite subextensions. -/
def finiteLevelSchemeConeIsLimit [Algebra.IsSeparable K L] :
    IsLimit (finiteLevelSchemeCone (L := L) f) := by
  letI : IsConnected (FiniteIntermediateField K L)ᵒᵖ := IsCofiltered.isConnected _
  refine isLimitOfIsPullbackOfIsConnected (finiteLevelToSpec f) _ (specCone K L)
    { hom := pullback.snd f (Spec.algebraMap K L)
      w E := (levelMap_snd f E.unop.1).symm } (fun E => ?_) (isLimitSpecCone K L)
  change IsPullback (levelMap f E.unop.1) (pullback.snd f (Spec.algebraMap K L))
    (pullback.snd f (Spec.algebraMap K E.unop.1)) (Spec.algebraMap E.unop.1 L)
  refine IsPullback.of_right ?_ (levelMap_snd f E.unop.1) (IsPullback.of_hasPullback f _)
  rw [levelMap_levelProjection, specAlgebraMap_comp]
  exact (IsPullback.of_hasPullback f _)

instance finiteLevelCompactSpace [Algebra.IsSeparable K L] [QuasiCompact f]
    (E : (FiniteIntermediateField K L)ᵒᵖ) :
    CompactSpace ((finiteLevelEtaleDiagram (L := L) f).obj E).left := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  exact QuasiCompact.compactSpace_of_compactSpace (levelProjection f E.unop.1)

instance finiteLevelQuasiSeparatedSpace [Algebra.IsSeparable K L] [QuasiSeparated f]
    (E : (FiniteIntermediateField K L)ᵒᵖ) :
    QuasiSeparatedSpace ((finiteLevelEtaleDiagram (L := L) f).obj E).left := by
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  exact quasiSeparatedSpace_of_quasiSeparated (levelProjection f E.unop.1)

instance finiteLevelTransitionAffine [Algebra.IsSeparable K L]
    {E F : (FiniteIntermediateField K L)ᵒᵖ} (a : E ⟶ F) :
    IsAffineHom ((finiteLevelEtaleDiagram (L := L) f).map a).left :=
  MorphismProperty.of_isPullback (isPullback_finiteLevelTransition f (leOfHom a.unop)).flip
    (isAffineHom_of_isAffine _)

end Langlands.Cohomology.EtaleBaseChangeFiniteLevel
