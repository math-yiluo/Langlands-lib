import Langlands.Stabilization.Local.WeightedReal.RealRegular
import Langlands.Endoscopy.GeometricTransfer.ArchSupport

/-! # Full and neutral centralizers in the real invariant quotient -/

noncomputable section

open CategoryTheory AlgebraicGeometry Set
open Langlands.Analysis Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer Transfer.Archimedean
open scoped CategoryTheory.MonObj Manifold ContDiff Topology
  SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- Conversion from the raw integral with full stabilizer to the moving
root times the integral with neutral stabilizer. -/
def realNormalization {G : GroupScheme (Spec (CommRingCat.of ℝ))} {α : G ≅ G}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (D : SourceData α) (N : ArchIntegrals.Neutral D) (p : Regular α) : ℂ :=
  (targetRoot p : ℂ) * ArchIntegrals.index D N p

/-- On the common smooth tests, the identity induces a linear equivalence
of the two invariant quotients. Compare their evaluations, regular spans
and semisimple support conditions, retaining both topologies. -/
def RealNormalizationStatement : Prop :=
  ∀ (h : Transfer.Archimedean.OrbitalStatement.{0})
    (G : GroupScheme (Spec (CommRingCat.of ℝ))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom] (α : G ≅ G)
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
    (D : SourceData α) (N : ArchIntegrals.Neutral D),
    let k := ArchIntegrals.source_converges D V h
    let A := realArchOrbital V D h
    let B := ArchIntegrals.invariant D N V k
    (∀ p, realNormalization D N p ≠ 0) ∧
    A.tests.kernel = B.tests.kernel ∧
    ∃ e : A.Q ≃ₗ[ℂ] B.Q,
      (∀ f, e (A.proj f) = B.proj f) ∧
      (∀ (p : Regular α) (y : A.Q), B.tests.eval p (e y) =
        realNormalization D N p * A.tests.eval p y) ∧
      (∀ S : Set (Regular α), realRegularSpan V D h S =
        Submodule.span ℂ {δ : A.Q →L[ℂ] ℂ | ∃ p ∈ S,
          δ.toLinearMap = (B.tests.eval p).comp e.toLinearMap}) ∧
      ∀ (δ : A.Q →L[ℂ] ℂ) (ε : B.Q →L[ℂ] ℂ), (∀ y, ε (e y) = δ y) →
        (∀ S : Set (rationalPoints G), δ ∈ A.supported S ↔ ε ∈ B.supported S) ∧
        ∀ s, δ ∈ realGeomAt V D h s ↔ ε ∈ ArchIntegrals.sourceOver D N V k (realOrbit α s)

end Langlands.Stabilization.Local.WeightedReal
