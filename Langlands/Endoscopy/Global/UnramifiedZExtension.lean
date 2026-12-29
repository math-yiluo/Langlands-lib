import Langlands.Endoscopy.Global.EllipticData
import Langlands.GroupScheme.ZExtension

/-! # A global z-extension with control of ramification of its kernel -/

open CategoryTheory AlgebraicGeometry
open Langlands.Stabilization.Geometric Langlands.Global Langlands.GroupScheme

namespace Langlands.Endoscopy.Global

/-- One global z-extension of a quasi-split connected reductive group can be chosen
with induced kernel unramified at every finite place where the group is unramified. -/
def UnramifiedZExtensionStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F))),
    IsConnectedReductive G → IsQuasiSplit G → ∃ z : ZExtension G, ∀ v : FinitePlace F,
      IsUnramifiedGroup v ((GroupScheme.baseChange (algebraBaseMap F (AtPlace F (.inr v)))).obj G) →
      IsUnramifiedGroup v
        ((GroupScheme.baseChange (algebraBaseMap F (AtPlace F (.inr v)))).obj z.Z.toGrp)

end Langlands.Endoscopy.Global
