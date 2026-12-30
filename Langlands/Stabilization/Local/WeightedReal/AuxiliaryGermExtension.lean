import Langlands.Stabilization.Local.WeightedReal.AuxiliaryStableKernel
import Langlands.Endoscopy.GeometricTransfer.ArchQuotients

/-! # Evaluation of real geometric distributions on auxiliary test functions -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open Langlands.Analysis Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer Transfer.Archimedean
open scoped CategoryTheory.MonObj Manifold ContDiff Topology
  SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

set_option maxHeartbeats 1800000 in
/-- The germ rule for the projection in MW II.1.10, used in V.2.1.
The auxiliary tests retain the topology of compact support downstairs. -/
def AuxiliaryGermExtensionStatement : Prop :=
  ∀ (h : Transfer.Archimedean.OrbitalStatement.{0})
    (H J : GroupScheme (Spec (CommRingCat.of ℝ))) [IsAffine H.X.left] [IsAffine J.X.left]
    [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom] [IsAffineHom J.X.hom]
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V (rationalPoints J)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints J)]
    (θ : H ≅ H) (φ : J ≅ J) (E : Auxiliary θ φ) (S : StableData E),
    let D := auxiliarySource S
    let A := realArchOrbital V D h
    let U := ArchIntegrals.aux S V
    letI := U.topology
    letI := U.addGroup
    letI := U.smul
    let O := fun R : Set (rationalPoints J) => ⋃ x ∈ R, realOrbit φ x
    (∀ R : Set (rationalPoints J), R.Finite → ∀ g : U.tests,
      ∃ f : A.tests.Test, ∀ x ∈ O R, f.val =ᶠ[𝓝 x] g.val) ∧
    ∃! P : realGeom V D h →ₗ[ℂ] U.tests →L[ℂ] ℂ,
      ∀ (δ : realGeom V D h) (R : Set (rationalPoints J)), R.Finite →
        δ.val ∈ A.supported (O R) → ∀ (g : U.tests) (f : A.tests.Test),
          (∀ x ∈ O R, f.val =ᶠ[𝓝 x] g.val) → P δ g = δ.val (A.proj f)

#check AuxiliaryGermExtensionStatement

end Langlands.Stabilization.Local.WeightedReal
