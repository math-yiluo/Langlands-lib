import Langlands.GroupScheme.ZExtension
import Langlands.GroupScheme.Reductive.QuasiSplit

/-! # Lifting quasi-splitness to a z-extension -/

universe u

open AlgebraicGeometry

namespace Langlands.GroupScheme

/-- A z-extension of a quasi-split group is quasi-split. -/
def ZExtensionQuasiSplitStatement : Prop :=
  ∀ (F : Type u) [Field F] (G : GroupScheme (Spec (CommRingCat.of F)))
    (z : ZExtension G), IsQuasiSplit G → IsQuasiSplit z.H

end Langlands.GroupScheme
