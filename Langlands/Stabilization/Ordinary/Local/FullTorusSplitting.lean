import Langlands.Stabilization.Ordinary.Local.FullCompletion
import Langlands.GroupScheme.Torus.CocharacterFieldTransport

/-! # Detecting a split torus at a full finite place -/

open AlgebraicGeometry Langlands.GroupScheme

namespace Langlands.Stabilization.Ordinary.Local

universe u

/-- If a torus splits over a Galois extension, a place with full
local degree detects whether it already splits over the base field. -/
def FullTorusSplittingStatement : Prop :=
  ∀ (F E : Type u) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E] (P : FullCompletion F E)
    (T : CommGroupScheme (Spec (CommRingCat.of F))),
    IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp →
    (IsSplitTorus ((CommGroupScheme.baseChange
      (algebraBaseMap F (P.v.adicCompletion F))).obj T).toGrp ↔ IsSplitTorus T.toGrp)

end Langlands.Stabilization.Ordinary.Local
