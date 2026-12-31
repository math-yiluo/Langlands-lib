import Langlands.Endoscopy.SimultaneousTransfer.GeometricNorm
import Langlands.GroupScheme.Derived.Basic

/-! # Affine characters along a geometric norm chart -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Endoscopy.SimultaneousTransfer
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- The geometric character comparison underlying the multiplier step in
MW V.2.1 (8). The target character is determined on the cocentre and
the two origins account for the affine scalar. -/
def NormCharacterStatement : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    (G H D : GroupScheme (Spec (CommRingCat.of K)))
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] (d : D ⟶ H), IsDerivedSubgroup d →
  ∀ (α : G ≅ G) (θ : H ≅ H) (N : NormChart α θ), N.WeylCompatibility →
  ∀ (B : Type) [CommGroup B] (u : rationalPoints G →* B),
    (∀ x p, u ((rationalTwist α).conj x p) = u p) →
    ∃! v : rationalPoints H →* B,
      (∀ z, v (rationalPoints.map d z) = 1) ∧
      (∀ t, v (N.targetT (N.ξPoints t)) = u (N.sourceT t)) ∧
      ∀ δ p, N.Related δ p → u p = v δ * (v N.e')⁻¹ * u N.e

#check NormCharacterStatement

end Langlands.Stabilization.Local.WeightedReal
