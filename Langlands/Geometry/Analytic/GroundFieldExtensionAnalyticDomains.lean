import Langlands.Geometry.Analytic.GroundFieldExtensionDomainEmbeddings
import Langlands.Geometry.Analytic.StrongDomainImageRecognition

/-! # Scalar extension of analytic domains -/

noncomputable section

open CategoryTheory Set

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u u' v w

namespace Langlands.Analytic.AffinoidAtlasPresentation.GroundFieldExtension

open SaturatedAtlasPresentation
open IndexedAffinoidAtlas.GroundFieldExtension (projection)

variable (K : Type u) [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  (L : Type u') [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]
  (S : SaturatedAtlasPresentation.{u, v, w} K) (D : S.AnalyticDomain)

private abbrev extendedPresentation (T : SaturatedAtlasPresentation.{u, v, w} K) :
    SaturatedAtlasPresentation.{u', max u' w, max u' w} L :=
  ofSaturation (IndexedAffinoidAtlas.GroundFieldExtension.presentation K L T.presentation.atlas)

private abbrev extendedDomainMap :
    extendedPresentation K L (S.domain D) ⟶ extendedPresentation K L S :=
  (compatibleMap K L ((SaturatedAtlasPresentation.compatibleFunctor (K := K)).map
    (S.domainInclusion D))).saturationExtension

private theorem extendedDomainMap_isDomainEmbedding :
    (extendedDomainMap K L S D).IsDomainEmbedding := by
  let f := (SaturatedAtlasPresentation.compatibleFunctor (K := K)).map (S.domainInclusion D)
  let g := compatibleMap K L f
  have hf : f.toStrongHom.IsDomainEmbedding := S.domainInclusion_isDomainEmbedding D
  exact (compatibleMap_isDomainEmbedding K L f hf).saturationExtension g.coherent

/-- The analytic domain obtained by extending the actual inclusion and
recognizing its image in the saturated scalar extension. -/
def extendedAnalyticDomain : (extendedPresentation K L S).AnalyticDomain :=
  strongDomainImage (extendedDomainMap K L S D) (extendedDomainMap_isDomainEmbedding K L S D)

/-- The scalar-extended domain has precisely the inverse-image carrier
under the actual projection. -/
theorem extendedAnalyticDomain_carrier :
    (extendedAnalyticDomain K L S D).carrier = projection K L S.presentation.atlas ⁻¹' D.carrier := by
  let f := (SaturatedAtlasPresentation.compatibleFunctor (K := K)).map (S.domainInclusion D)
  have hf : f.toStrongHom.IsDomainEmbedding := S.domainInclusion_isDomainEmbedding D
  change range (compatibleMap K L f).baseMap = _
  rw [compatibleMap_range_domainEmbedding K L f hf]
  change projection K L S.presentation.atlas ⁻¹' range (S.domainInclusion D).baseMap = _
  rw [S.range_domainInclusion_baseMap]

/-- The scalar extension of the analytic domain is isomorphic to the
constructed domain in the scalar-extended ambient space. -/
def extendedAnalyticDomainIso :
    (localizedFunctor K L).obj (localizationFunctor.obj (S.domain D)) ≅
      localizationFunctor.obj ((extendedPresentation K L S).domain
        (extendedAnalyticDomain K L S D)) :=
  strongDomainImageIso (extendedDomainMap K L S D) (extendedDomainMap_isDomainEmbedding K L S D)

theorem extendedAnalyticDomainIso_hom_inclusion :
    (extendedAnalyticDomainIso K L S D).hom ≫
        (extendedPresentation K L S).localizedDomainInclusion
          (extendedAnalyticDomain K L S D) =
      (localizedFunctor K L).map (S.localizedDomainInclusion D) := by
  change _ = (localizedFunctor K L).map (localizationFunctor.map (S.domainInclusion D))
  rw [localizedFunctor_map]
  exact strongDomainImageIso_hom_inclusion _ _

/-- The actual scalar extension on localized saturated atlases preserves
analytic-domain embeddings. -/
theorem isAnalyticDomainEmbedding_localizedFunctor_map
    {V W : LocalizedCategory.{u, v, w} (K := K)} {j : V ⟶ W}
    (hj : IsAnalyticDomainEmbedding j) :
    IsAnalyticDomainEmbedding ((localizedFunctor K L).map j) := by
  revert j
  obtain ⟨B, rfl⟩ := localizedObjectEquiv.surjective W
  intro j hj
  obtain ⟨D, e, rfl⟩ := hj
  rw [Functor.map_comp]
  have hkey : IsAnalyticDomainEmbedding ((localizedFunctor K L).map (B.localizedDomainInclusion D)) := by
    rw [← extendedAnalyticDomainIso_hom_inclusion K L B D]
    exact (isAnalyticDomainEmbedding_domainι (localizationFunctor.obj (extendedPresentation K L B))
      (extendedAnalyticDomain K L B D)).iso_comp (extendedAnalyticDomainIso K L B D)
  exact hkey.iso_comp ((localizedFunctor K L).mapIso e)

end Langlands.Analytic.AffinoidAtlasPresentation.GroundFieldExtension
