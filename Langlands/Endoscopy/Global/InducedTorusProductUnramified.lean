import Langlands.Endoscopy.Global.EllipticData
import Langlands.GroupScheme.Torus.InducedProducts

/-! # Unramified places of products of induced tori -/

open AlgebraicGeometry
open Langlands.Global Langlands.Stabilization.Geometric
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Endoscopy.Global

/-- A product of induced tori unramified at the same finite place is unramified there. -/
def InducedTorusProductUnramifiedStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T U : CommGroupScheme (Spec (CommRingCat.of F)))
    (v : FinitePlace F), IsInducedTorus T → IsInducedTorus U →
    IsUnramifiedGroup v (baseChanged F (AtPlace F (.inr v)) T.toGrp) →
    IsUnramifiedGroup v (baseChanged F (AtPlace F (.inr v)) U.toGrp) →
      IsUnramifiedGroup v (baseChanged F (AtPlace F (.inr v)) (CommGroupScheme.prod T U).toGrp)

end Langlands.Endoscopy.Global
