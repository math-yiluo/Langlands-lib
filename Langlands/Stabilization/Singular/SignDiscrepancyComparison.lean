import Langlands.GroupScheme.Rational.InnerDiscrepancyGaloisPull
import Langlands.GroupScheme.Reductive.QuasiSplit
import Langlands.GroupScheme.Adjoint.Isomorphism

/-! # Comparison of the adjoint cocycles used in the sign -/

namespace Langlands.Stabilization.Singular

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Langlands.AlgebraicGeometry.PointTopology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Two local identifications with a common group from quasi-split sources whose
relative discrepancies are adjoint-valued admit a rational identification of
sources carrying one discrepancy into the other after twisting. -/
def SignDiscrepancyComparisonStatement : Prop :=
  ∀ (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω] [CharZero F] [IsAlgClosure F Ω]
    (G H J A B : GroupScheme (Spec (CommRingCat.of F))), IsQuasiSplit G → IsQuasiSplit H →
    ∀ (q : G ⟶ A) (p : H ⟶ B) (hq : IsAdjointQuotient q) (hp : IsAdjointQuotient p)
      (e : LocalGroupIso G J (ringTest F Ω)) (f : LocalGroupIso H J (ringTest F Ω))
      (ξ : Cocycle A (ringTest F Ω)) (ζ : Cocycle B (ringTest F Ω)),
      e.HasDiscrepancy hq.innerAction ξ → f.HasDiscrepancy hp.innerAction ζ →
      ∃ (i : G ≅ H) (b : ringTest F Ω ⟶ A.X),
        ∀ {T : Over (Spec (CommRingCat.of F))} (u v : T ⟶ ringTest F Ω),
          (ξ.twist b).toFun u v ≫ (hq.mapIso hp i).hom.hom.hom = ζ.toFun u v

end Langlands.Stabilization.Singular
