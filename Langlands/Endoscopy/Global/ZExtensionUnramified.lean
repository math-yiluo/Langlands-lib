import Langlands.Endoscopy.Global.EllipticData
import Langlands.GroupScheme.ZExtension

/-! # Unramified places of a z-extension -/

open AlgebraicGeometry
open Langlands.Global Langlands.Stabilization.Geometric
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Endoscopy.Global

/-- At a finite place, the source of a z-extension is unramified exactly when
both the quotient and the central kernel are unramified. -/
def ZExtensionUnramifiedStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    (z : ZExtension G) (v : FinitePlace F),
    IsUnramifiedGroup v (baseChanged F (AtPlace F (.inr v)) z.H) ↔
      IsUnramifiedGroup v (baseChanged F (AtPlace F (.inr v)) G) ∧
      IsUnramifiedGroup v (baseChanged F (AtPlace F (.inr v)) z.Z.toGrp)

end Langlands.Endoscopy.Global
