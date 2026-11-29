import Langlands.Geometry.Analytic.GroundFieldExtensionEtaleProof
import Langlands.Geometry.Analytic.LocalizedGroundFieldExtensionPoints

/-! # Scalar extension of analytic étale and quasi-étale objects and coverings -/

noncomputable section

universe u u' v

namespace Langlands.Analytic.SaturatedAtlasPresentation

open _root_.CategoryTheory Set Topology
open AffinoidAtlasPresentation.GroundFieldExtension

variable (K : Type u) [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  (L : Type u') [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]
  (X : LocalizedCategory.{u, v, v} (K := K))

local notation "E" => localizedFunctor K L

/-- Extend the actual étale objects over `X` and all their over-morphisms. -/
@[simps! obj_left obj_hom map_left]
def EtaleSite.groundFieldExtension : EtaleSite X ⥤ EtaleSite ((E).obj X) where
  obj U := MorphismProperty.Over.mk ⊤ ((E).map U.hom) ((groundFieldExtensionEtale K L U.hom).1 U.prop)
  map {U V} f := MorphismProperty.Over.homMk ((E).map f.left)
    (((E).map_comp f.left V.hom).symm.trans (congrArg (E).map (MorphismProperty.Over.w f)))
  map_id U := by
    ext
    exact (E).map_id U.left
  map_comp f g := by
    ext
    exact (E).map_comp f.left g.left

/-- Extend the actual quasi-étale objects over `X` and all their over-morphisms. -/
@[simps! obj_left obj_hom map_left]
def QuasiEtaleSite.groundFieldExtension : QuasiEtaleSite X ⥤ QuasiEtaleSite ((E).obj X) where
  obj U := MorphismProperty.Over.mk ⊤ ((E).map U.hom) ((groundFieldExtensionEtale K L U.hom).2 U.prop)
  map {U V} f := MorphismProperty.Over.homMk ((E).map f.left)
    (((E).map_comp f.left V.hom).symm.trans (congrArg (E).map (MorphismProperty.Over.w f)))
  map_id U := by
    ext
    exact (E).map_id U.left
  map_comp f g := by
    ext
    exact (E).map_comp f.left g.left

/-- Joint surjectivity of an étale covering is preserved by scalar extension. -/
theorem EtaleSite.map_groundFieldExtension_mem_precoverage
    {U : EtaleSite X} {R : Presieve U} (hR : R ∈ etalePrecoverage X U) :
    R.map (groundFieldExtension K L X) ∈ etalePrecoverage ((E).obj X)
      ((groundFieldExtension K L X).obj U) := by
  let F := groundFieldExtension K L X
  apply mem_etalePrecoverage_iff.mpr
  intro x
  obtain ⟨V, f, hf, y, hy⟩ := mem_etalePrecoverage_iff.mp hR (pointProjection K L U.left x)
  obtain ⟨z, _, hz⟩ := exists_localizedPoint K L f.left y x hy
  exact ⟨F.obj V, F.map f, Presieve.map_map hf, z, hz⟩

/-- Finite chart-image neighbourhoods of a quasi-étale covering extend to
finite chart-image neighbourhoods of the extended covering. -/
theorem QuasiEtaleSite.map_groundFieldExtension_mem_precoverage
    {U : QuasiEtaleSite X} {R : Presieve U} (hR : R ∈ quasiEtalePrecoverage X U) :
    R.map (groundFieldExtension K L X) ∈ quasiEtalePrecoverage ((E).obj X)
      ((groundFieldExtension K L X).obj U) := by
  classical
  let F := groundFieldExtension K L X
  apply mem_quasiEtalePrecoverage_iff.mpr
  intro x
  obtain ⟨σ, hσ, hn, hcharts⟩ := mem_quasiEtalePrecoverage_iff.mp hR (pointProjection K L U.left x)
  choose V f i hf hT using fun T : σ => hcharts T.val T.property
  let T' (T : σ) := localizedSpaceFunctor.map ((E).map (f T).left) ''
    range ((localizedObjectEquiv.symm ((E).obj (V T).left)).presentation.atlas.chart (extendedChart K L (i T)))
  let : Finite σ := hσ.to_subtype
  refine ⟨range T', finite_range T', ?_, ?_⟩
  · let x' : localizedSpaceFunctor.obj ((E).obj U.left) := x
    change ⋃₀ range T' ∈ 𝓝 x'
    rw [sUnion_range]
    have hUnion : ⋃₀ σ = ⋃ T : σ, localizedSpaceFunctor.map (f T).left ''
        range ((localizedObjectEquiv.symm (V T).left).presentation.atlas.chart (i T)) := by
      rw [sUnion_eq_iUnion]
      exact iUnion_congr hT
    rw [hUnion] at hn
    exact iUnion_chartImages_mem_nhds_after_extension K L (fun T => (f T).left) i x hn
  · rintro _ ⟨T, rfl⟩
    exact ⟨F.obj (V T), F.map (f T), extendedChart K L (i T), Presieve.map_map (hf T), rfl⟩

end Langlands.Analytic.SaturatedAtlasPresentation
