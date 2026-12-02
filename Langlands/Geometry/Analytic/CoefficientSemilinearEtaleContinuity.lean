import Langlands.Geometry.Analytic.CompletedGaloisEquivariantSiteContinuity

/-! # Continuity of scalar extension with a coefficient action on étale sites -/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open Langlands.Analytic.CompatibleAtlasPresentation (localizedSaturationFunctor)
open Langlands.Analytic.SaturatedAtlasPresentation (GroundFieldExtensionEtaleStatement etale
  quasiEtale)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v z

namespace Langlands.Analytic.SpaceOverField

open CompleteUltrametricField

/-- The Hausdorff analytic spaces of the étale test sites are the Hausdorff
analytic spaces of the coefficient semilinear functor: the two object
properties are the same condition. -/
def fixedFieldHausdorffToCompatible (K : CompleteUltrametricField.{u}) :
    (fixedFieldHausdorffProperty.{u, v} K).FullSubcategory ⥤
      (hausdorffCompatibleProperty.{u, v} K).FullSubcategory :=
  ObjectProperty.ιOfLE fun _ h => h

variable {K L : CompleteUltrametricField.{u}} (e : K ⟶ L)
  (hc : CoefficientActionContinuityStatement.{u, v, z})
  (G : Type z) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (φ : G →* CoefficientAutomorphisms e)
  (hφ : ∀ a : L, Continuous fun g : G => coefficientFieldMap (φ g) a)

/-- Scalar extension along `e` with the action of `G` through coefficient
automorphisms, on the Hausdorff spaces indexing the étale test sites. -/
abbrev coefficientSemilinearExtension :
    (fixedFieldHausdorffProperty.{u, v} K).FullSubcategory ⥤ SemilinearGSpace.{u, v} G :=
  fixedFieldHausdorffToCompatible K ⋙ coefficientSemilinearGSpaceFunctor e hc G φ hφ

variable (hE : GroundFieldExtensionEtaleStatement.{u, u, max u v})
  (X : (fixedFieldHausdorffProperty.{u, v} K).FullSubcategory)

local notation "E" => coefficientSemilinearExtension e hc G φ hφ

/-- Extend an étale arrow along `e`, with the coefficient action of `G` on the
scalar extensions. -/
def coefficientEtaleExtension :
    FixedFieldHausdorffSite etale X ⥤ SemilinearEquivariantEtaleSite ((E).obj X) :=
  MorphismProperty.Comma.lift
    (MorphismProperty.Over.forget _ ⊤ X ⋙ Over.post E)
    (fun U => varyingFieldEtale_fixedFieldMap _
      ((localizedExtend_etale_quasiEtale e hE U.hom.hom).1 U.prop))
    (fun _ => trivial) (fun _ => trivial)

private theorem coefficientEtaleExtension_points_map
    {U V : FixedFieldHausdorffSite etale X} (f : V ⟶ U)
    (x : L.underlyingSpace.obj ((localizedExtend e).obj V.left.obj)) :
    (coefficientEtaleExtension e hc G φ hφ hE X ⋙
      SemilinearGSpace.forgetOver varyingFieldEtale ((E).obj X) ⋙
        varyingFieldEtalePoints _).map f x =
      L.underlyingSpace.map ((localizedExtend e).map f.left.hom) x := by
  change (forget TopCat).map (underlyingSpaceFunctor.map
    ((fixedFieldAnalyticInclusion L).map ((localizedExtend e).map f.left.hom))) x = _
  rw [underlyingSpaceFunctor_map_fixedFieldAnalyticInclusion]
  rfl

/-- Scalar extension along `e` sends jointly surjective étale families to
jointly surjective families. -/
theorem coefficientEtaleExtension_precoverage_le :
    fixedFieldHausdorffPrecoverage etale X ≤
      (semilinearEquivariantEtalePrecoverage ((E).obj X)).comap
        (coefficientEtaleExtension e hc G φ hφ hE X) := by
  intro U R hR
  have h : (semilinearEquivariantEtalePrecoverage ((E).obj X)).comap
      (coefficientEtaleExtension e hc G φ hφ hE X) =
      Types.jointlySurjectivePrecoverage.comap (coefficientEtaleExtension e hc G φ hφ hE X ⋙
        SemilinearGSpace.forgetOver varyingFieldEtale ((E).obj X) ⋙
          varyingFieldEtalePoints _) := by
    rw [semilinearEquivariantEtalePrecoverage, varyingFieldEtalePrecoverage,
      ← Precoverage.comap_comp, ← Precoverage.comap_comp]
    rfl
  rw [h, Presieve.mem_comap_jointlySurjectivePrecoverage_iff]
  rw [fixedFieldHausdorffPrecoverage, Presieve.mem_comap_jointlySurjectivePrecoverage_iff] at hR
  intro x
  let x' : L.underlyingSpace.obj ((localizedExtend e).obj U.left.obj) := x
  obtain ⟨V, f, hf, y, hy⟩ := hR ((localizedExtendProjection e).app U.left.obj x')
  obtain ⟨z, -, hz⟩ := exists_localizedExtendPoint e f.left.hom y x' hy
  exact ⟨V, f, hf, z, (coefficientEtaleExtension_points_map e hc G φ hφ hE X f z).trans hz⟩

/-- Every cospan of étale test objects has a commutative square over it whose
image after scalar extension along `e` is a pullback of equivariant test
objects. -/
theorem coefficientEtaleExtension_hasImagePullbacks :
    Langlands.Sheaf.HasImagePullbacks (coefficientEtaleExtension e hc G φ hφ hE X) := by
  intro U V W f g
  obtain ⟨P, p₁, p₂, hw, hpb⟩ := FixedFieldHausdorffSite.exists_etalePullback f g
  refine ⟨P, p₁, p₂, hw, ?_⟩
  let F : SemilinearEquivariantEtaleSite ((E).obj X) ⥤ SpaceOverField.{u, v} :=
    MorphismProperty.Over.forget _ ⊤ _ ⋙ Over.forget _ ⋙ SemilinearGSpace.forget
  apply IsPullback.of_map_of_faithful F
  have hq : quasiEtale ((localizedSaturationFunctor (K := K.carrier)).map f.left.hom) :=
    SaturatedAtlasPresentation.etale_le_quasiEtale _ (FixedFieldHausdorffSite.etale_left f)
  have hq' := (localizedExtend_etale_quasiEtale e hE f.left.hom).2 hq
  have h₁ := localizedExtend_isPullback_of_quasiEtale e hq hpb
  exact fibreInclusion_isPullback_of_quasiEtale hq' h₁

/-- Scalar extension of étale test objects along `e`, with the coefficient
action of `G`, is continuous for the jointly surjective étale topologies. -/
theorem coefficientEtaleExtension_isContinuous :
    (coefficientEtaleExtension e hc G φ hφ hE X).IsContinuous
      (fixedFieldHausdorffTopology etale X) (semilinearEquivariantEtaleTopology ((E).obj X)) :=
  (coefficientEtaleExtension_hasImagePullbacks e hc G φ hφ hE X).isContinuous _ _
    (coefficientEtaleExtension_precoverage_le e hc G φ hφ hE X)

end Langlands.Analytic.SpaceOverField
