import Langlands.TraceFormula.Local.RaoLogarithmStatement

/-! # A real nilpotent logarithm in a closed subgroup -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Endoscopy.Weighted Langlands.TraceFormula.Local
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- Unipotence in the ambient group gives a unique representation-nilpotent
logarithm in the Lie algebra of the closed subgroup. -/
def RealRaoLogarithmStatement
    {J G : GroupScheme (Spec (CommRingCat.of ℝ))}
    [IsAffineHom J.X.hom] [IsAffineHom G.X.hom]
    (j : J ⟶ G) (z : rationalPoints J) : Prop :=
  IsClosedSubgroup j → IsUnipotentRational (rationalPoints.map j z) →
  ∃! X : RationalLie.Space J, IsLieExponential J X z ∧
    ∀ (n : ℕ) (ρ : MatrixRepresentation J (Fin n)), IsNilpotent (ρ.kernelDifferential ℝ X)

#check RealRaoLogarithmStatement

end Langlands.Stabilization.Local.WeightedReal
