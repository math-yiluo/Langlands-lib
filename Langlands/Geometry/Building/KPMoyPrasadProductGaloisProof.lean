import Langlands.Geometry.Building.KPMoyPrasadGaloisRootFormula
import Langlands.Geometry.Building.TorusFiltration.WeaklyInducedMoyPrasadGalois

/-! # Coefficient equivariance of the product comparison -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

set_option maxHeartbeats 400000 in
/-- The specified unramified product comparison is equivariant for the automorphisms of the
maximal unramified extension over the base field. -/
theorem unramifiedMoyPrasadProductGalois : UnramifiedMoyPrasadProductGaloisStatement.{u} := by
  intro F _ _ _ _ G _ P t L x r s hr hrs hs hWeak φ hφ
  have : Smooth (baseChanged F (inertiaFixedField F) G).X.hom :=
    L.buildingData.isConnectedReductive.smooth
  with_reducible
    exact L.moyPrasadGalois_of_weaklyInducedGalois
      minimalCongruentMoyPrasadOfWeaklyInduced_galois x hφ

end Langlands.Geometry.Building
