import Langlands.Endoscopy.Transfer.ExponentialOrbital

/-! # Central lifts after restricting an exponential chart -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer.Exponential
open Langlands.GroupScheme SimultaneousTransfer Weighted
open scoped SimultaneousTransfer.PointInstances Weighted.RationalLie
attribute [local instance] actualDescentLieTop
universe u

/-- A geometrically invariant clopen neighborhood upstairs separates translates
with different central character. Its image cuts out a smaller exponential chart
with a lift whose exponential map agrees with the given map. -/
def AuxiliaryLiftStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {H J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom H.X.hom] [IsAffine H.X.left] [IsAffine J.X.left]
    [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    {θ : H ≅ H} {E : Auxiliary θ (Iso.refl J)} (S : Stable E),
    ∃ W : Set (rationalPoints J), 1 ∈ W ∧ IsClopen W ∧ IsClopen (E.project '' W) ∧
      (∀ x y, geometricConjugate (Iso.refl J) x y → x ∈ W → y ∈ W) ∧
      (∀ c p, p ∈ W → E.includeCenter c * p ∈ W → S.χ c = 1) ∧
      ∀ L : Chart θ, ∃ R : Chart θ, R.V = L.V ∩ E.project '' W ∧
        ∃ h : R.U ⊆ L.U, (∀ x : R.U, (R.exp x).val = (L.exp ⟨x.val, h x.property⟩).val) ∧
          ∃ B : Lift S R, B.W = W ∩ E.project ⁻¹' L.V

end Langlands.Endoscopy.Transfer.Exponential
