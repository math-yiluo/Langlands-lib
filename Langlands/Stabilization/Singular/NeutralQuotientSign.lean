import Langlands.Stabilization.Singular.CentralizerSign
import Langlands.Stabilization.Geometric.Descent.SemisimpleCentralizer

/-! # Sign of a semisimple centralizer under an induced central quotient -/

namespace Langlands.Stabilization.Singular

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Geometric.Descent

set_option autoImplicit false

/-- At a semisimple section and its image, the neutral centralizers have the
same sign, even if the full centralizers are disconnected. -/
def NeutralQuotientSignStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (Z : CommGroupScheme (Spec (CommRingCat.of F)))
    (H G : GroupScheme (Spec (CommRingCat.of F))) (i : Z.toGrp ⟶ H) (p : H ⟶ G)
    (h : Geometric.Descent.CentralQuotient i p) (x : rationalPoints H),
    SemisimplePoint.IsSemisimple x →
    centralizerSign h.source x = centralizerSign h.target (rationalPoints.map p x)

end Langlands.Stabilization.Singular
