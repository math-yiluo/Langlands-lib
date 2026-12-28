import Langlands.Stabilization.Local.WeightedReal.RealAdjointFiber
import Langlands.Stabilization.Local.WeightedReal.CentralReduction
import Langlands.Stabilization.Local.WeightedReal.RealMultiplier
import Langlands.Endoscopy.SimultaneousTransfer.Auxiliary

/-! # The direct sum over real derived cosets -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer Transfer.Archimedean
open scoped CategoryTheory.MonObj Manifold ContDiff Topology
  SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- In the chart of an inner twist, closure under the multipliers of
MW V.2.1 (8), normalized to have value one at the origin. -/
def ClosedUnderAffineCharacters {G : GroupScheme (Spec (CommRingCat.of ℝ))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
    {α : G ≅ G} (D : SourceData α) (h : Transfer.Archimedean.OrbitalStatement.{0})
    (M : Submodule ℂ ((realArchOrbital V D h).Q →L[ℂ] ℂ)) : Prop :=
  let A := realArchOrbital V D h
  ∀ δ ∈ M, ∀ (χ : rationalPoints G →* ℂˣ)
    (hm : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ (fun z => (χ z : ℂ))),
    (∀ x y, χ ((rationalTwist α).conj x y) = χ y) →
    ∀ ε : A.Q →L[ℂ] ℂ, (∀ f, ε (A.proj f) = δ (A.proj (smoothTestMul V hm f))) → ε ∈ M

set_option maxHeartbeats 1000000 in
/-- MW V.2.1 (6), p. 497, splitting for any subspace preserved by the
character action. Cosets are indexed without a choice of representatives. -/
def DerivedSplittingStatement : Prop :=
  ∀ (G H : GroupScheme (Spec (CommRingCat.of ℝ))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom] [IsAffineHom H.X.hom]
    (d : H ⟶ G), IsConnectedReductive G → IsDerivedSubgroup d →
    (∀ (τ : H ≅ H) (c : Polynomial ℝ), RealAdjointFiberStatement τ c) →
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
      (α : G ≅ G), GeometricallyInner α →
    ∀ (h : Transfer.Archimedean.OrbitalStatement.{0}) (D : SourceData α),
    let A := realArchOrbital V D h
    let N := (rationalPoints.map d).range
    let P := fun S : Set.range (leftFibre N) => A.supported S.val
    iSupIndep P ∧
    ∀ M : Submodule ℂ (A.Q →L[ℂ] ℂ), ClosedUnderAffineCharacters V D h M →
      realGeom V D h ⊓ M = ⨆ S, (realGeom V D h ⊓ M) ⊓ P S

#check ClosedUnderAffineCharacters
#check DerivedSplittingStatement

end Langlands.Stabilization.Local.WeightedReal
