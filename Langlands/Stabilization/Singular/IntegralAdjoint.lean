import Langlands.Stabilization.Singular.AdjointDescent
import Langlands.GroupScheme.IntegralModel.IntegralPointDescent
import Langlands.GroupScheme.IntegralModel.SplitIntegralPoints

/-! # Normalization of the integral level by adjoint lifts -/

noncomputable section
open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Singular
open GroupScheme hiding geometricPoint
open Geometric.Descent
open TwistedElliptic (Geom Gal geometricPoint)
open Endoscopy.Weighted.LieOrbitFactor
set_option autoImplicit false
universe u v

/-- A geometric torus point integral on the root lattice has a central
adjustment integral in the split torus. If its adjoint class is rational,
the resulting rational automorphism preserves the original level. -/
def IntegralAdjointStatement : Prop :=
  ∀ (R F : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field F] [CharZero F] [Algebra R F] [IsFractionRing R F]
    (B : Type u) [CommRing B] [IsDomain B] [Algebra R B] [Algebra B (AlgebraicClosure F)]
    [IsScalarTower R B (AlgebraicClosure F)] [IsIntegralClosure B R (AlgebraicClosure F)]
    [IsFractionRing B (AlgebraicClosure F)]
    (G : GroupScheme (Spec (CommRingCat.of F))), IsConnectedReductive G →
    ∀ (M : IntegralModel R F G) (N : Type u) [Finite N]
      (i : splitTorus (Spec (CommRingCat.of B)) N ⟶ (M.baseChange B (AlgebraicClosure F)).group),
      IsClosedSubgroup i →
    ∀ (X : Type v) [AddCommGroup X] (Q : AddSubgroup X) (b : Module.Basis N ℤ X)
      (pin : (Multiplicative X →* (AlgebraicClosure F)ˣ) →* Geom G),
      (∀ p, pin p = GaloisPointComparison.baseChangeCoeffEquiv F (AlgebraicClosure F) G
        ((M.baseChange B (AlgebraicClosure F)).genericSplitTorusValue i
        (fun n => p (ofAdd (b n))))) →
      (∀ p : Multiplicative X →* (AlgebraicClosure F)ˣ,
        (∀ q : Q, p (ofAdd q.val) = 1) → pin p ∈ Subgroup.center (Geom G)) →
      ∀ p : Multiplicative X →* (AlgebraicClosure F)ˣ, (∀ q : Q, p (ofAdd q.val) ∈
        (Units.map (algebraMap B (AlgebraicClosure F)).toMonoidHom).range) →
      pin p ∈ adjointLifts (Gal F) (Geom G) →
      (∃ z ∈ Subgroup.center (Geom G), pin p * z ∈
        (M.baseChange B (AlgebraicClosure F)).coefficientIntegralPoints F (AlgebraicClosure F)) ∧
      ∃ a : G ≅ G, (∀ g : Geom G, geomMap a.hom g = pin p * g * (pin p)⁻¹) ∧
        (∀ g : rationalPoints G, rationalPoints.map a.hom g ∈ M.integralPoints ↔
          g ∈ M.integralPoints) ∧
        ∀ g : rationalPoints G, geometricPoint g ∈ pin.range → rationalPoints.map a.hom g = g

end Langlands.Stabilization.Singular
