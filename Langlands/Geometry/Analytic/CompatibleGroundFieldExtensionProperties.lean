import Langlands.Geometry.Analytic.GroundFieldChangingSpaceFunctor
import Langlands.Geometry.Analytic.GroundFieldExtensionEtaleStatement
import Langlands.Geometry.Analytic.GroundFieldExtensionHausdorff
import Langlands.Geometry.Analytic.LocalizedGroundFieldSaturationComparison

/-! # Scalar extension of étale, quasi-étale and Hausdorff compatible spaces -/

noncomputable section

open CategoryTheory

universe u v

namespace Langlands.Analytic.CompleteUltrametricField

open AffinoidAtlasPresentation.GroundFieldExtension
open CompatibleAtlasPresentation (localizedSaturationFunctor)
open SaturatedAtlasPresentation (GroundFieldExtensionEtaleStatement etale quasiEtale)

variable {K L : CompleteUltrametricField.{u}} (e : K ⟶ L)
variable {Y X : K.CompatibleAnalyticCategory.{u, v}}

/-- The étale and quasi-étale predicates transport from saturated scalar
extension to the actual scalar-extension functor on compatible atlases. -/
theorem localizedExtend_etale_quasiEtale
    (h : GroundFieldExtensionEtaleStatement.{u, u, max u v}) (f : Y ⟶ X) :
    (etale ((localizedSaturationFunctor (K := K.carrier)).map f) →
      etale ((localizedSaturationFunctor (K := L.carrier)).map ((localizedExtend e).map f))) ∧
    (quasiEtale ((localizedSaturationFunctor (K := K.carrier)).map f) →
      quasiEtale ((localizedSaturationFunctor (K := L.carrier)).map ((localizedExtend e).map f))) := by
  let := e.normedAlgebra
  let a := Arrow.isoOfNatIso (localizedSaturationExtendIso e) (Arrow.mk f)
  obtain ⟨he, hq⟩ := h K L ((localizedSaturationFunctor (K := K.carrier)).map f)
  exact ⟨fun hf => (etale.arrow_mk_iso_iff a).mp (he hf),
    fun hf => (quasiEtale.arrow_mk_iso_iff a).mp (hq hf)⟩

/-- The compatible scalar extension of a Hausdorff space is Hausdorff. -/
theorem t2Space_localizedExtend (X : K.CompatibleAnalyticCategory.{u, v})
    (hX : T2Space (K.underlyingSpace.obj X)) :
    T2Space (L.underlyingSpace.obj ((localizedExtend e).obj X)) := by
  obtain ⟨A, rfl⟩ := (CompatibleAtlasPresentation.localizedObjectEquiv
    (K := K.carrier)).surjective X
  let := e.normedAlgebra
  let : T2Space A.presentation.space := hX
  change T2Space (L.underlyingSpace.obj
    (((CompatibleAtlasPresentation.localizationFunctor : K.CompatibleCategory.{u, v} ⥤ _) ⋙
      localizedExtend e).obj A))
  rw [localizedExtend_factor]
  exact IndexedAffinoidAtlas.GroundFieldExtension.t2Space_chartSystem K L A.presentation.atlas

end Langlands.Analytic.CompleteUltrametricField
