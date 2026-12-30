import Langlands.Stabilization.Local.WeightedReal.RealOrbitTopology
import Langlands.TraceFormula.Local.EquisingularJ

/-! # Compact control by the neutral centralizer of a real semisimple part -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Endoscopy SimultaneousTransfer Langlands.TraceFormula.Local
open scoped CategoryTheory.MonObj SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- For compact support on a single twisted class, conjugators are bounded
modulo the real points of the connected semisimple centralizer. -/
def RealJordanControlStatement
    {G : GroupScheme (Spec (CommRingCat.of ℝ))} [IsAffine G.X.left]
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (θ : G ≅ G) (p : rationalPoints G) : Prop :=
  let B := rationalTwist θ
  IsConnectedReductive G → FiniteGeometricOuterOrder θ →
    ∃ (s : rationalPoints G) (A : SemisimpleModel θ s)
      (u : rationalPoints (identityComponent A.Z)),
      let j := identityComponentι A.Z ≫ A.i
      let z := rationalPoints.map j u
      IsClosedSubgroup j ∧ IsConnectedReductive (identityComponent A.Z) ∧
      IsUnipotentRational z ∧ p = z * s ∧ B.centralizer p ≤ B.centralizer s ∧
      ∀ S : Set (rationalPoints G), IsCompact S →
        ∃ K : Set (rationalPoints G), IsCompact K ∧
          ∀ g, B.conj g p ∈ S → ∃ y : neutralPoints A.i, y.val⁻¹ * g ∈ K

#check RealJordanControlStatement

end Langlands.Stabilization.Local.WeightedReal
