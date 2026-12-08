import Langlands.Shimura.PEL.HarrisKottwitzCoefficientExtension

/-! # Natural maps of coefficient systems on a smooth trait model -/

noncomputable section

namespace Langlands.Shimura.PEL.HarrisKottwitz

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits
open Langlands.Cohomology Langlands.Geometry.EtaleDerivedSections Langlands.Geometry.EtaleInverseImage

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

universe u v w

section Lift

variable {O K R : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
variable [Algebra O K] [IsFractionRing O K] [CommRing R]
variable {η X : Scheme.{u}} (p : η ⟶ Spec (.of K)) (f : X ⟶ Spec (.of O)) [Smooth f]
variable (j : η ⟶ X) (sq : IsPullback j p f (Spec.algebraMap O K))
variable {J : Type v} [Category.{w} J]
variable {A B : J ⥤ ModuleSheaf X R} (hB : ∀ i, IsFiniteLocallyConstantEtaleSheaf (B.obj i))
variable (g : A ⋙ inverseImage j R ⟶ B ⋙ inverseImage j R)

/-- A natural morphism over the generic fibre lifts to the smooth model when
the target at each stage is finite locally constant. -/
def finiteLocallyConstantNaturalExtension : A ⟶ B where
  app i := ((inverseImage_map_bijective_of_smoothTrait p f j sq (hB i)).surjective (g.app i)).choose
  naturality {i k} θ := by
    apply ((inverseImage_map_bijective_of_smoothTrait p f j sq (hB k)).injective)
    rw [Functor.map_comp, Functor.map_comp,
      ((inverseImage_map_bijective_of_smoothTrait p f j sq (hB i)).surjective (g.app i)).choose_spec,
      ((inverseImage_map_bijective_of_smoothTrait p f j sq (hB k)).surjective (g.app k)).choose_spec]
    exact g.naturality θ

/-- The extension restricts to the prescribed natural morphism. -/
theorem inverseImage_finiteLocallyConstantNaturalExtension_app (i : J) :
    (inverseImage j R).map ((finiteLocallyConstantNaturalExtension p f j sq hB g).app i) =
      g.app i :=
  ((inverseImage_map_bijective_of_smoothTrait p f j sq (hB i)).surjective (g.app i)).choose_spec

/-- The component of a natural extension is the unique lift of its generic component. -/
theorem finiteLocallyConstantNaturalExtension_app_eq (i : J) (a : A.obj i ⟶ B.obj i)
    (ha : (inverseImage j R).map a = g.app i) :
    (finiteLocallyConstantNaturalExtension p f j sq hB g).app i = a :=
  (inverseImage_map_bijective_of_smoothTrait p f j sq (hB i)).injective
    ((inverseImage_finiteLocallyConstantNaturalExtension_app p f j sq hB g i).trans ha.symm)

end Lift

section Reverse

variable {J : Type v} [Category.{w} J]
variable {C : Type*} [Category* C] [Preadditive C]
variable {A B : J ⥤ C} (u : A ⟶ B) (v : ∀ i, B.obj i ⟶ A.obj i) (a : ℕ)
variable (hu : ∀ i, u.app i ≫ v i = a • 𝟙 _) (hv : ∀ i, v i ≫ u.app i = a • 𝟙 _)

/-- Reverse maps that compose with a natural morphism to the same scalar in
both orders become natural after multiplying by that scalar. -/
def weightedReverseNatTrans : B ⟶ A where
  app i := a • v i
  naturality {i k} θ := by
    calc
      B.map θ ≫ (a • v k) = (v i ≫ u.app i) ≫ B.map θ ≫ v k := by
        simp [hv]
      _ = v i ≫ A.map θ ≫ u.app k ≫ v k := by
        simp only [Category.assoc, ← u.naturality_assoc θ]
      _ = (a • v i) ≫ A.map θ := by
        simp [hu]

end Reverse

end Langlands.Shimura.PEL.HarrisKottwitz
