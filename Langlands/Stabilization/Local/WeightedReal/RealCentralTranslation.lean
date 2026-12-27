import Langlands.Stabilization.Local.WeightedReal.RealGeometric
import Langlands.Stabilization.Local.WeightedReal.Equisingular
import Langlands.Stabilization.Local.WeightedReal.OrbitalPairing
import Langlands.Endoscopy.GeometricTransfer.ArchCentralTranslation

/-! # Central translation on the real invariant quotient and the orbital span -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open Langlands.Analysis Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer Transfer.Archimedean
open scoped CategoryTheory.MonObj Manifold ContDiff Topology
  SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

/-- Reuse the same Haar and quotient measures at an equal stabilizer. -/
def moveOrbitMeasure {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [MeasurableSpace X] [BorelSpace X] {dg : Measure X} {H K : Subgroup X}
    (e : H = K) (u : OrbitMeasure dg H) : OrbitMeasure dg K := e ▸ u

set_option maxHeartbeats 1000000 in
/-- MW V.2.1 (7) on the geometric space and the orbital generators. The
regular coordinates allow independently chosen full stabilizer measures. -/
def RealCentralTranslationStatement : Prop :=
  ∀ (h : Transfer.Archimedean.OrbitalStatement.{0})
    (G : GroupScheme (Spec (CommRingCat.of ℝ))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
    (α : G ≅ G) (D : SourceData α) (z : centralPoints G),
    let A := realArchOrbital V D h
    let P := ArchIntegrals.Central.pull V z
    let r := CentralTranslation.regular α z
    ∃! T : A.Q ≃L[ℂ] A.Q,
      (∀ f, T (A.proj f) = A.proj (P f)) ∧
      (∀ p : Regular α, ∃ e : (rationalTwist α).centralizer p.val =
          (rationalTwist α).centralizer (r p).val,
        ∀ q, A.tests.eval p (T q) =
          (haarScalarFactor (moveOrbitMeasure e (D.orbit p)).dh (D.orbit (r p)).dh : ℂ)⁻¹ *
            A.tests.eval (r p) q) ∧
      (∀ S : Set (rationalPoints G), ∀ δ ∈ A.supported S,
        δ.comp T.toContinuousLinearMap ∈ A.supported ((z.val * ·) '' S)) ∧
      (∀ δ : A.Q →L[ℂ] ℂ, δ.comp T.toContinuousLinearMap ∈ realGeom V D h ↔
        δ ∈ realGeom V D h) ∧
      ∀ (C : ∀ p, RealCentralizer α p),
        let N := fun p => neutralPoints (C p).i
        ∀ (hN : ∀ p, N p ≤ (rationalTwist α).centralizer p)
          (hint : ∀ (t : OrbitalDatum N) (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)),
            Integrable (weightedOrbit (rationalTwist α) t.point (hN t.point) D.ω f.val) t.orbit.ν),
          let O := orbitalForm (rationalTwist α) N hN D.ω
            (manifoldTestFunctions 𝓘(ℝ, V) (rationalPoints G)).subtype hint
          (∀ t : OrbitalDatum N, ∃ e : N t.point = N (z.val * t.point),
            (O t).comp P = O
              { point := z.val * t.point
                dg := t.dg
                haar := t.haar
                orbit := moveOrbitMeasure e t.orbit }) ∧
          ∀ δ : A.Q →L[ℂ] ℂ,
            ((δ.comp T.toContinuousLinearMap).comp A.proj).toLinearMap ∈ orbitalSpan O ↔
              (δ.comp A.proj).toLinearMap ∈ orbitalSpan O

end Langlands.Stabilization.Local.WeightedReal
