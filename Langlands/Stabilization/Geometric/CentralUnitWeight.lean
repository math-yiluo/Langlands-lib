import Langlands.Stabilization.Geometric.Descent.CentralUnits

/-! # The descent weights of a rational central section -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

open GroupScheme Global Descent

/-- The centralizer of a central section is the ambient group. Its component
stabilizers are trivial and the invariant indicator tests just membership
in the outside levels. -/
def CentralUnitWeightStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G)
    {Z : CommGroupScheme (Spec (CommRingCat.of F))} (i : Z.toGrp ⟶ G), IsCentral i →
    ∀ z : rationalPoints Z.toGrp,
      let x := rationalPoints.map i z
      (G.pointCentralizer x).IsRepresentedBy (𝟙 G) ∧ IsIso (neutralι hG x) ∧
      IsElliptic hG x ∧ Nat.card (RationalComponents hG x) = 1 ∧
      Nat.card (StableComponents hG x) = 1 ∧
      (∀ H : Subgroup (RationalComponents hG x), Nat.card H = 1) ∧
      ∀ (S : Finset (Place F)) (K : Levels G),
        invariantWeight hG S K x = if z ∈ centralUnits S i K then 1 else 0

end Langlands.Stabilization.Geometric
