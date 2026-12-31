import Langlands.Endoscopy.Transfer.ExponentialOrbital

/-! # Stabilizers on the full ordinary exponential graph -/

open CategoryTheory AlgebraicGeometry MulAction
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer.Exponential
open Langlands.GroupScheme SimultaneousTransfer Weighted Weighted.RationalLie
open scoped SimultaneousTransfer.PointInstances Weighted.RationalLie

universe u

/-- Positive powers, uniqueness of a logarithm on the series graph, and equality of
the full rational centralizer with the Lie stabilizer. -/
def ExponentialStabilizerStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (x : Space G) (g : rationalPoints G), IsLieExponential G x g →
      (∀ n : ℕ, 0 < n → IsLieExponential G (n • x) (g ^ n)) ∧
      (∀ y : Space G, IsLieExponential G y g → x = y) ∧
      ∀ α : G ≅ G, α = Iso.refl G →
        (rationalTwist α).centralizer g = stabilizer (rationalPoints G) x

end Langlands.Endoscopy.Transfer.Exponential
