import Langlands.Cohomology.ArtinComparison.EtaleObjectCohomology
import Langlands.Cohomology.ArtinComparison.Leray

/-! # The geometric effacement input to Artin comparison -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.Geometry.EtaleDerivedSections

namespace Langlands.Cohomology.ArtinComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Étale-local effacement of positive classical cohomology on affine étale objects
of smooth complex schemes with analytified finite locally constant coefficients. -/
def ArtinEtaleLocalEffacementStatement : Prop :=
  ∀ (X : Over (Spec (.of ℂ))) [Smooth X.hom] [QuasiCompact X.hom]
    (R : Type) [CommRing R] (F : ModuleSheaf X.left R),
    IsFiniteLocallyConstantEtaleSheaf F →
    ∀ (q : ℕ) (x : complexPoints X) (U : X.left.Etale) [IsAffine U.left]
      (z : (complexEtalePoint X x).fiber.obj U)
      (a : ((sectionsOnEtaleObject X R U).rightDerived (q + 1)).obj ((inverseImage X R).obj F)),
      ∃ (V : X.left.Etale) (f : V ⟶ U) (v : (complexEtalePoint X x).fiber.obj V),
        (complexEtalePoint X x).fiber.map f v = z ∧
          (NatTrans.rightDerived (sectionsOnEtaleObjectMap X R f) (q + 1)).app
            ((inverseImage X R).obj F) a = 0

/-- An affine étale object refines any pointed étale neighborhood. -/
theorem exists_affineEtaleRefinement (X : Over (Spec (.of ℂ))) [LocallyOfFiniteType X.hom]
    (x : complexPoints X) (U : X.left.Etale) (z : (complexEtalePoint X x).fiber.obj U) :
    ∃ (V : X.left.Etale) (f : V ⟶ U) (v : (complexEtalePoint X x).fiber.obj V),
      IsAffine V.left ∧ (complexEtalePoint X x).fiber.map f v = z := by
  let p := complexEtalePoint X x
  have h := Functor.IsCoverDense.is_cover
    (G := Scheme.AffineEtale.Spec X.left) (K := X.left.smallEtaleTopology) U
  obtain ⟨W, _, ⟨V, g, f, _, rfl⟩, w, hw⟩ := p.jointly_surjective _ h z
  have hV : IsAffine ((Scheme.AffineEtale.Spec X.left).obj V).left := by
    rw [Scheme.AffineEtale.Spec_obj_left]
    infer_instance
  refine ⟨(Scheme.AffineEtale.Spec X.left).obj V, f, p.fiber.map g w, hV, ?_⟩
  rw [p.fiber.map_comp] at hw
  exact hw

/-- Artin's local effacement implies the positive-degree input to Leray. -/
theorem artinComparisonHigherDirectImage_of_effacement (h : ArtinEtaleLocalEffacementStatement) :
    ArtinComparisonHigherDirectImageStatement := by
  intro X _ _ R _ F hF q
  let G := (inverseImage X R).obj F
  apply isZero_higherDirectImage_of_effaced X R G (q + 1)
  intro x U z a
  obtain ⟨W, g, w, hW, hw⟩ := exists_affineEtaleRefinement X x U z
  have := hW
  let P := higherDirectImagePresheaf X R G (q + 1)
  let s := P.map g.op a
  let e (W : X.left.Etale) := higherDirectImagePresheafEvaluationIso X R G (q + 1) W
  obtain ⟨V, f, v, hv, ha⟩ := h X R F hF q x W w ((e W).hom s)
  refine ⟨V, f ≫ g, v, ?_, ?_⟩
  · let p := complexEtalePoint X x
    change p.fiber.map (f ≫ g) v = z
    rw [p.fiber.map_comp]
    change p.fiber.map g (p.fiber.map f v) = z
    rw [hv, hw]
  · have hs := ConcreteCategory.congr_hom
      (higherDirectImagePresheafEvaluationIso_naturality X R G (q + 1) f) s
    change (e V).hom (P.map f.op s) = _ at hs
    have hzero : P.map f.op s = 0 :=
      (ModuleCat.mono_iff_injective (e V).hom).mp inferInstance
        (hs.trans (ha.trans (map_zero _).symm))
    change P.map (f ≫ g).op a = 0
    rw [op_comp, P.map_comp]
    exact hzero

/-- The comparison follows from invertibility of the unit and Artin's local effacement. -/
theorem artinCohomologyComparison_of_unit_and_effacement
    (hunit : ArtinComparisonUnitStatement) (heff : ArtinEtaleLocalEffacementStatement) :
    ArtinCohomologyComparisonStatement :=
  artinCohomologyComparison_of_unit_and_acyclic hunit
    (artinComparisonHigherDirectImage_of_effacement heff)

end Langlands.Cohomology.ArtinComparison
