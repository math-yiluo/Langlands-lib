import Langlands.Geometry.Analytic.CompletedGaloisEquivariantSite
import Langlands.Geometry.Analytic.QuasiEtaleCompactProbeTopology

/-! # Ordinary coverings on Hausdorff analytic test objects -/

noncomputable section

open CategoryTheory
open Langlands.Analytic.CompatibleAtlasPresentation (localizedSaturationFunctor)
open Langlands.Analytic.SaturatedAtlasPresentation (compactProbeQuasiEtaleTopology etale
  etalePrecoverage quasiEtale)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v

namespace Langlands.Analytic.SpaceOverField

variable {K : CompleteUltrametricField.{u}}
  (X : (fixedFieldHausdorffProperty.{u, v} K).FullSubcategory)

/-- Saturate a Hausdorff test arrow and each triangle over the base. -/
def fixedFieldHausdorffSaturationOver
    (P : MorphismProperty (SaturatedAtlasPresentation.LocalizedCategory.{u, max u v, max u v}
      (K := K.carrier))) :
    FixedFieldHausdorffSite P X ⥤ P.Over ⊤ (localizedSaturationFunctor.obj X.obj) :=
  MorphismProperty.Comma.lift (MorphismProperty.Over.forget _ ⊤ X ⋙
    Over.post ((fixedFieldHausdorffProperty K).ι ⋙ localizedSaturationFunctor))
    (fun U => U.prop) (fun _ => trivial) (fun _ => trivial)

/-- A family of Hausdorff étale objects covers when it is jointly surjective. -/
def fixedFieldHausdorffEtaleTopology : GrothendieckTopology (FixedFieldHausdorffSite etale X) :=
  ((etalePrecoverage (localizedSaturationFunctor.obj X.obj)).comap
    (fixedFieldHausdorffSaturationOver X etale)).toGrothendieck

/-- A family of Hausdorff quasi-étale objects covers when its saturated arrows
generate a sieve that covers for the compact-probe topology. -/
def fixedFieldHausdorffQuasiEtaleTopology :
    GrothendieckTopology (FixedFieldHausdorffSite quasiEtale X) :=
  ((compactProbeQuasiEtaleTopology (localizedSaturationFunctor.obj X.obj)).toPrecoverage.comap
    (fixedFieldHausdorffSaturationOver X quasiEtale)).toGrothendieck

end Langlands.Analytic.SpaceOverField
