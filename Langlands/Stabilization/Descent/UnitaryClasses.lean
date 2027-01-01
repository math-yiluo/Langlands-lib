import Langlands.Stabilization.Descent.UnitaryAction
import Langlands.Stabilization.Descent.ParameterClasses
import Langlands.Stabilization.Descent.ParameterChambers

/-! # Descent coordinates of the degree-four unitary identity -/

noncomputable section
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.PrenormParameters

open TwistedElliptic UnitaryOrbit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Classical in
/-- The positive pair in the fibre of the stable orbit of the identity,
with the actual torus point, Weyl function and based normalizer lifts. -/
def UnitaryClassesStatement : Prop :=
  ∀ (C : UnitaryOrbit.Chart) (E : Diagonal C) {M : Model E.A C.D} (K : Comparison M)
    (J : ClassComparison C.hG K) (H : ChamberComparison K)
    (x : Geom C.L.group) (p : MW.Parameter E.A C.D), E.realizes x p →
    let a := J.point (unitaryPoint C)
    let q := K.pair p.val
    a.val = 1 ∧ K.phi (chiOrd C.hG E.A C.D (MW.cls C.hG (unitaryPoint C))) =
      J.chiDesc (orbitClass a) ∧
    q ∈ H.H.fibre (J.chiDesc (orbitClass a)) ∧ E.ab q.mu = (-1, 1) ∧
    (∀ σ : Gal ℚ,
      (∀ y : E.A.T.Target, E.ab (M.coords.act (q.omega σ) y) =
        if outer C.a σ then (E.ab y).swap else E.ab y) ∧
      ∃ n, C.lift σ n ∧ E.A.T.Carries E.A.T n (show E.A.T.weyl from q.omega σ).val ∧
        E.A.Based n σ (C.q x) (C.D.z σ * C.q x) ∧
        n * (C.D.translatedCochain x σ)⁻¹ ∈ C.L.connectedPoints (C.q x)) ∧
    ∀ b : (space C.hG C.θ).Point,
      J.chiDesc (orbitClass b) = q.classOf ↔ StablyConjugate C.hG C.θ 1 b.val

end Langlands.Stabilization.Descent.PrenormParameters
