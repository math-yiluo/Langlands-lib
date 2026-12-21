import Langlands.Stabilization.Elliptic.RegularTransfer
import Langlands.Stabilization.Elliptic.SL2.Realization
import Langlands.Stabilization.Elliptic.SL2.TraceIndex

/-! # Strongly regular elliptic classes of SL₂ -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.SL2

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup Endoscopy.EllipticSL2
open scoped CategoryTheory.MonObj

set_option autoImplicit false

/-- The geometric classes of nonsplit trace are exactly the strongly regular
elliptic classes. Identify the torus for every choice of rational representative. -/
def StrongIndexStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ∀ E : Quadratics F, Presentation E)
    (I : TraceIndex p),
    (∃ e : EllipticTrace F ≃ StrongClass F (group F), ∀ t, (e t).geometric = I.cl t) ∧
    (∀ a : Choice F (group F), IsSimplyConnected a.derived ∧ IsIso a.scToTorus) ∧
    ∀ (E : Quadratics F) (z : RegularPoints (p E).d)
      (r : StrongRepresentative F (group F)), r.stable = geometric z.val →
      letI : Fact (¬ IsSquare (p E).d) := ⟨(p E).nonsquare⟩
      Nonempty (r.a.torus ≅ WeilGm.normOneCommGroupScheme (CommRingCat.of F)
        (Extension (p E).d)) ∧ Nat.card (kottwitzGroup r.a) = 2

end Langlands.Stabilization.Elliptic.SL2
