import Langlands.Stabilization.Local.WeightedReal.Equisingular

/-! # Topology of the real twisted orbit with neutral stabilizer -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology
open Langlands.GroupScheme Langlands.Endoscopy SimultaneousTransfer Langlands.QuotientIntegration
open scoped CategoryTheory.MonObj SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- The real twisted orbit is locally closed. Its neutral algebraic stabilizer has
finite index in the full centralizer, and the semisimple orbit map is proper. -/
def RealOrbitTopologyStatement
    {M : GroupScheme (Spec (CommRingCat.of ℝ))} [IsAffine M.X.left]
    [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom]
    (_hM : IsConnectedReductive M) (τ : M ≅ M) (_hτ : FiniteGeometricOuterOrder τ)
    (p : rationalPoints M) (C : RealCentralizer τ p) : Prop :=
  let B := rationalTwist τ
  let H := neutralPoints C.i
  let h : H ≤ B.centralizer p := (schemeCentralizer M τ p C.Z C.i C.represents).2.1
  IsLocallyClosed {q | B.IsConjugate ⊤ p q} ∧
    (H.subgroupOf (B.centralizer p)).FiniteIndex ∧
    (TwistedSemisimple τ p → IsProperMap (cosetOrbit B p h))

#check RealOrbitTopologyStatement

end Langlands.Stabilization.Local.WeightedReal
