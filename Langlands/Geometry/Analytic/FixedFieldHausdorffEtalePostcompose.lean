import Langlands.Geometry.Analytic.FixedFieldHausdorffEtaleRestriction
import Langlands.Sheaf.Equivariant.AnalyticEtaleInvariantPullback
import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction

/-!
# Restriction of Hausdorff étale sheaves along an étale map of bases

Let `t : X' ⟶ X` be a map of Hausdorff compatible analytic spaces over a fixed
field `K` that is étale on saturated presentations. Composing structure maps with
`t` sends Hausdorff étale test objects over `X'` to Hausdorff étale test objects
over `X`. This functor is continuous for the jointly surjective topologies, so
sheaves on the Hausdorff étale site of `X` restrict to sheaves on that of `X'`.
Through saturation, the functor is postcomposition on the étale sites of the
saturated presentations, and the restriction of sheaves agrees with ordinary
étale restriction.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open Langlands.Analytic.CompatibleAtlasPresentation (localizedSaturationFunctor)
open Langlands.Analytic.SaturatedAtlasPresentation
open Langlands.Sheaf (HasImagePullbacks)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w w'

namespace Langlands.Analytic.SpaceOverField

open CompleteUltrametricField

variable {K : CompleteUltrametricField.{u}}
  {X' X : (fixedFieldHausdorffProperty.{u, v} K).FullSubcategory} (t : X' ⟶ X)
  (ht : etale ((localizedSaturationFunctor (K := K.carrier)).map t.hom))

/-- Compose the structure map of a Hausdorff étale test object over `X'` with
the étale map `t : X' ⟶ X`. -/
abbrev fixedFieldHausdorffEtalePostcompose :
    FixedFieldHausdorffSite etale X' ⥤ FixedFieldHausdorffSite etale X :=
  MorphismProperty.Over.map ⊤ (f := t) ht

/-- Postcomposition keeps the underlying points of test objects and their maps. -/
theorem fixedFieldHausdorffEtalePostcompose_points :
    fixedFieldHausdorffEtalePostcompose t ht ⋙ fixedFieldHausdorffPoints etale X =
      fixedFieldHausdorffPoints etale X' :=
  rfl

/-- Postcomposition sends jointly surjective families to jointly surjective
families. -/
theorem fixedFieldHausdorffEtalePostcompose_precoverage_le :
    fixedFieldHausdorffPrecoverage etale X' ≤
      (fixedFieldHausdorffPrecoverage etale X).comap
        (fixedFieldHausdorffEtalePostcompose t ht) := by
  have h : (fixedFieldHausdorffPrecoverage etale X).comap
        (fixedFieldHausdorffEtalePostcompose t ht) =
      Types.jointlySurjectivePrecoverage.comap
        (fixedFieldHausdorffEtalePostcompose t ht ⋙ fixedFieldHausdorffPoints etale X) := by
    rw [fixedFieldHausdorffPrecoverage, ← Precoverage.comap_comp]
  rw [h, fixedFieldHausdorffEtalePostcompose_points]
  exact le_rfl

/-- Every cospan of Hausdorff étale test objects over `X'` has a commutative
square over it whose image over `X` is a pullback. -/
theorem fixedFieldHausdorffEtalePostcompose_hasImagePullbacks :
    HasImagePullbacks (fixedFieldHausdorffEtalePostcompose t ht) := by
  intro U V W f g
  obtain ⟨P, p₁, p₂, hw, hpb⟩ := FixedFieldHausdorffSite.exists_etalePullback f g
  refine ⟨P, p₁, p₂, hw, ?_⟩
  let F : FixedFieldHausdorffSite etale X ⥤ K.CompatibleAnalyticCategory.{u, v} :=
    MorphismProperty.Over.forget _ ⊤ X ⋙ Over.forget X ⋙ (fixedFieldHausdorffProperty K).ι
  apply IsPullback.of_map_of_faithful F
  exact hpb

/-- Postcomposition with an étale map is continuous for the jointly surjective
topologies. -/
theorem fixedFieldHausdorffEtalePostcompose_isContinuous :
    (fixedFieldHausdorffEtalePostcompose t ht).IsContinuous
      (fixedFieldHausdorffTopology etale X') (fixedFieldHausdorffTopology etale X) :=
  (fixedFieldHausdorffEtalePostcompose_hasImagePullbacks t ht).isContinuous _ _
    (fixedFieldHausdorffEtalePostcompose_precoverage_le t ht)

variable (A : Type w) [Category.{w'} A]

/-- Restrict a sheaf on the Hausdorff étale site of `X` to that of `X'`: its
value on a test object `U ⟶ X'` is its value on `U ⟶ X' ⟶ X`. -/
def fixedFieldHausdorffEtaleSheafRestriction :
    Sheaf (fixedFieldHausdorffTopology etale X) A ⥤
      Sheaf (fixedFieldHausdorffTopology etale X') A :=
  letI := fixedFieldHausdorffEtalePostcompose_isContinuous t ht
  (fixedFieldHausdorffEtalePostcompose t ht).sheafPushforwardContinuous A
    (fixedFieldHausdorffTopology etale X') (fixedFieldHausdorffTopology etale X)

section Saturation

variable {Y' Y : LocalizedCategory.{u, max u v, max u v} (K := K.carrier)}
  (i' : (localizedSaturationFunctor (K := K.carrier)).obj X'.obj ≅ Y')
  (i : (localizedSaturationFunctor (K := K.carrier)).obj X.obj ≅ Y)
  {f : Y' ⟶ Y} (hf : etale f)
  (hsq : (localizedSaturationFunctor (K := K.carrier)).map t.hom ≫ i.hom = i'.hom ≫ f)

include hsq in
/-- Saturation intertwines postcomposition with `t` and postcomposition with an
étale map `f` of the saturated presentations forming a commutative square with
`t` through the identifications `i'` and `i`. Both functors keep the underlying
saturated test object. -/
def fixedFieldHausdorffEtaleSaturationPostcomposeIso :
    fixedFieldHausdorffEtaleSaturation X' i' ⋙ EtaleSite.postcomposeEtale hf ≅
      fixedFieldHausdorffEtalePostcompose t ht ⋙ fixedFieldHausdorffEtaleSaturation X i :=
  NatIso.ofComponents
    (fun U => MorphismProperty.Over.isoMk (Iso.refl _) (by
      change 𝟙 _ ≫ ((localizedSaturationFunctor (K := K.carrier)).map (U.hom.hom ≫ t.hom) ≫
          i.hom) = ((localizedSaturationFunctor (K := K.carrier)).map U.hom.hom ≫ i'.hom) ≫ f
      rw [Category.id_comp, Functor.map_comp, Category.assoc, hsq, Category.assoc]))
    (fun g => by
      ext
      change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
      rw [Category.comp_id, Category.id_comp]
      rfl)

include hsq in
/-- Through saturation, restriction of Hausdorff étale sheaves along `t` is
ordinary étale restriction along `f`. -/
def fixedFieldHausdorffEtaleRestrictionPostcomposeIso :
    fixedFieldHausdorffEtaleRestriction X i A ⋙ fixedFieldHausdorffEtaleSheafRestriction t ht A ≅
      (EtaleSite.postcomposeEtale hf).sheafPushforwardContinuous A (etaleTopology Y')
          (etaleTopology Y) ⋙
        fixedFieldHausdorffEtaleRestriction X' i' A :=
  letI := fixedFieldHausdorffEtalePostcompose_isContinuous t ht
  letI := fixedFieldHausdorffEtaleSaturation_isContinuous X i
  letI := fixedFieldHausdorffEtaleSaturation_isContinuous X' i'
  letI : (fixedFieldHausdorffEtaleSaturation X' i' ⋙ EtaleSite.postcomposeEtale hf).IsContinuous
      (fixedFieldHausdorffTopology etale X') (etaleTopology Y) :=
    Functor.isContinuous_comp _ _ _ (etaleTopology Y') _
  Functor.sheafPushforwardContinuousComp'
      (fixedFieldHausdorffEtaleSaturationPostcomposeIso t ht i' i hf hsq).symm A
      (fixedFieldHausdorffTopology etale X') (fixedFieldHausdorffTopology etale X)
      (etaleTopology Y) ≪≫
    (Functor.sheafPushforwardContinuousComp' (Iso.refl _) A
      (fixedFieldHausdorffTopology etale X') (etaleTopology Y') (etaleTopology Y)).symm

end Saturation

end Langlands.Analytic.SpaceOverField
