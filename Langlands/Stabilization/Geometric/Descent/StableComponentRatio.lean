import Langlands.Stabilization.Geometric.Descent.CentralTranslation
import Langlands.Stabilization.Geometric.Descent.Components

/-! # The stable centralizer index and geometric conjugacy -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme GroupScheme.IdentityComponent GroupScheme.GaloisPointComparison

/-- With connected centralizer upstairs, the rational points of the component
scheme downstairs are exactly the central rational translations preserving the
geometric class. The formula is evaluated on geometric lifts of the component. -/
def StableComponentRatioStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (Z : CommGroupScheme (Spec (CommRingCat.of F)))
    (G Q : GroupScheme (Spec (CommRingCat.of F))) (i : Z.toGrp ⟶ G) (q : G ⟶ Q)
    (h : CentralQuotient i q) (x : rationalPoints G),
    ConnectedSpace (fullCentralizer h.source x).group.X.left →
    let y := rationalPoints.map q x
    let D := fullCentralizer h.target y
    let P := Components.model D.group
    let L := AlgebraicClosure F
    let xL := rationalExtend F L G x
    ∃ e : StableComponents h.target y ≃* extendedClassStabilizer h.central x L,
      (∀ (d : rationalPoints P.group) (c : rationalPoints (baseChanged F L D.group))
        (g : rationalPoints (baseChanged F L G)),
        rationalPoints.map (P.extend L).proj c = rationalExtend F L P.group d →
        rationalPoints.map ((GroupScheme.baseChange (baseMap F L)).map q) g =
          rationalPoints.map ((GroupScheme.baseChange (baseMap F L)).map D.hom) c →
        rationalExtend F L G (rationalPoints.map i (e d).val) = g⁻¹ * xL * g * xL⁻¹) ∧
      (∀ d, d ∈ (componentMap h.target y).range ↔ (e d).val ∈ classStabilizer h.central x) ∧
      Nat.card (StableComponents h.target y) = Nat.card (extendedClassStabilizer h.central x L)

end Langlands.Stabilization.Geometric.Descent
