import Langlands.Stabilization.Local.WeightedReal.OrbitalStableProjection
import Langlands.Stabilization.Local.WeightedReal.OrbitalAuxiliaryDescent
import Langlands.Stabilization.Local.WeightedReal.AuxiliaryStableKernel

/-! # Stable representatives for projections of real orbital forms -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.Analysis Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer Transfer.Archimedean
open scoped CategoryTheory.MonObj Manifold ContDiff Topology
  SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

set_option maxHeartbeats 2300000 in
/-- The orbital case of MW V.2.1 (6) with stability tested on auxiliary functions. -/
def AuxiliaryOrbitalProjectionStatement : Prop :=
  Transfer.Archimedean.CentralAverageStatement.{0} →
  ∀ (h : Transfer.Archimedean.OrbitalStatement.{0})
    (H J B : GroupScheme (Spec (CommRingCat.of ℝ))) [IsAffine H.X.left] [IsAffine J.X.left]
    [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom] [IsAffineHom J.X.hom]
    [IsAffine B.X.left] [LocallyOfFiniteType B.X.hom] [IsAffineHom B.X.hom]
    (d : B ⟶ J), IsDerivedSubgroup d →
    (∀ (τ : B ≅ B) (c : Polynomial ℝ), RealAdjointFiberStatement τ c) →
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [ChartedSpace V (rationalPoints J)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints J)]
      (θ : H ≅ H) (φ : J ≅ J) (E : Auxiliary θ φ) (S : StableData E), S.Coherent →
    ∀ (dc : Measure (rationalPoints E.C.toGrp)) [dc.IsHaarMeasure]
      (Z : ∀ p, RealCentralizer φ p) (hint : RealOrbitalIntegrable V (auxiliarySource S) Z),
    let D := auxiliarySource S
    let A := realArchOrbital V D h
    let M := realOrbital V D Z h hint
    let K := regularSumKernel V D h
    let L := fun c : rationalPoints E.C.toGrp =>
      ArchIntegrals.Central.pull V (⟨E.includeCenter c, E.central _ c⟩ : centralPoints J)
    ∃ a : A.tests.Test →ₗ[ℂ] auxiliaryTests S V,
      (∀ f y, (a f).val y = ∫ c, (S.χ c : ℂ) * f.val (E.includeCenter c * y) ∂dc) ∧
      Function.Surjective a ∧
      ∃ P : M →ₗ[ℂ] auxiliaryTests S V →ₗ[ℂ] ℂ,
        (∀ δ f, P δ (a f) = ∫ c, (S.χ c : ℂ) * δ.val (A.proj (L c f)) ∂dc) ∧
        ∀ δ : M, (∀ g, AuxiliaryRegularSumsVanish V S g → P δ g = 0) ↔
          ∃ ε : M, P ε = P δ ∧ ∀ f ∈ K, ε.val (A.proj f) = 0

#check AuxiliaryOrbitalProjectionStatement

end Langlands.Stabilization.Local.WeightedReal
