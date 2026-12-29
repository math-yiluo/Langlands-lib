import Langlands.Stabilization.Local.WeightedReal.OrbitalCentralTransform
import Langlands.Endoscopy.Transfer.ArchimedeanCentralAverage

/-! # Central integration on real auxiliary tests -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.Analysis Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer Transfer.Archimedean
open scoped CategoryTheory.MonObj Manifold ContDiff Topology
  SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

set_option maxHeartbeats 1700000 in
/-- The integral of a raw orbital form against translates factors uniquely
through the central average onto the actual auxiliary tests. -/
def OrbitalAuxiliaryDescentStatement : Prop :=
  Transfer.Archimedean.CentralAverageStatement.{0} →
  ∀ (H J : GroupScheme (Spec (CommRingCat.of ℝ))) [IsAffine H.X.left] [IsAffine J.X.left]
    [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom] [IsAffineHom J.X.hom]
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V (rationalPoints J)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints J)]
    (θ : H ≅ H) (φ : J ≅ J) (E : Auxiliary θ φ) (S : StableData E)
    (dc : Measure (rationalPoints E.C.toGrp)) [dc.IsHaarMeasure]
    (D : SourceData φ) (Z : ∀ p, RealCentralizer φ p) (hint : RealOrbitalIntegrable V D Z),
    let O := orbitalSpan (realOrbitForm V D Z hint)
    let T := ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints J)
    let L := fun c : rationalPoints E.C.toGrp =>
      ArchIntegrals.Central.pull V (⟨E.includeCenter c, E.central _ c⟩ : centralPoints J)
    ∃ A : T →ₗ[ℂ] auxiliaryTests S V,
      (∀ f y, (A f).val y = ∫ c, (S.χ c : ℂ) * f.val (E.includeCenter c * y) ∂dc) ∧
      Function.Surjective A ∧
      (∀ (F : O) (f : T), Integrable (fun c => (S.χ c : ℂ) * F.val (L c f)) dc) ∧
      ∃! P : O →ₗ[ℂ] auxiliaryTests S V →ₗ[ℂ] ℂ,
        ∀ F f, P F (A f) = ∫ c, (S.χ c : ℂ) * F.val (L c f) ∂dc

#check OrbitalAuxiliaryDescentStatement

end Langlands.Stabilization.Local.WeightedReal
