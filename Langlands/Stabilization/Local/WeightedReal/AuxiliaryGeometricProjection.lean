import Langlands.Stabilization.Local.WeightedReal.AuxiliaryGermExtension
import Langlands.Endoscopy.Transfer.ArchimedeanCentralAverage

/-! # The natural projection of real geometric distributions to auxiliary quotients -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open Langlands.Analysis Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer Transfer.Archimedean
open scoped CategoryTheory.MonObj Manifold ContDiff Topology
  SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

set_option maxHeartbeats 2400000 in
/-- The real germ projection descends to the auxiliary quotient, agrees with the
central integral and carries stable distributions to the stable quotient. -/
def AuxiliaryGeometricProjectionStatement : Prop :=
  Transfer.Archimedean.CentralAverageStatement.{0} →
  ∀ (h : Transfer.Archimedean.OrbitalStatement.{0})
    (H J : GroupScheme (Spec (CommRingCat.of ℝ))) [IsAffine H.X.left] [IsAffine J.X.left]
    [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V (rationalPoints J)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints J)]
    (θ : H ≅ H) (φ : J ≅ J) (E : Auxiliary θ φ) (S : StableData E)
    (dc : Measure (rationalPoints E.C.toGrp)) [dc.IsHaarMeasure],
    let D := auxiliarySource S
    let A := realArchOrbital V D h
    let k := ArchIntegrals.stable_converges S V h
    let B := ArchIntegrals.upstairs S V k
    let O := fun R : Set (rationalPoints J) => ⋃ x ∈ R, realOrbit φ x
    let Y := fun x : rationalPoints H => {y | (rationalTwist θ).IsConjugate ⊤ x (E.project y)}
    let L := fun c : rationalPoints E.C.toGrp =>
      ArchIntegrals.Central.pull V (⟨E.includeCenter c, E.central _ c⟩ : centralPoints J)
    ∃! P : realGeom V D h →ₗ[ℂ] B.geometric Y,
      (∀ (δ : realGeom V D h) (R : Set (rationalPoints J)), R.Finite →
        δ.val ∈ A.supported (O R) → ∀ (g : B.tests.Test) (f : A.tests.Test),
          (∀ x ∈ O R, f.val =ᶠ[𝓝 x] g.val) →
            (P δ).val (B.proj g) = δ.val (A.proj f)) ∧
      (∀ (δ : realGeom V D h) (f : A.tests.Test) (g : B.tests.Test),
        (∀ y, g.val y = ∫ c, (S.χ c : ℂ) * f.val (E.includeCenter c * y) ∂dc) →
        Integrable (fun c => (S.χ c : ℂ) * δ.val (A.proj (L c f))) dc ∧
        (P δ).val (B.proj g) = ∫ c, (S.χ c : ℂ) * δ.val (A.proj (L c f)) ∂dc) ∧
      ∀ (δ : realGeom V D h) (Z : Set (rationalPoints J)), δ.val ∈ A.supported Z →
        (P δ).val ∈ B.supported Z ∧
        (S.Coherent → (∀ f ∈ regularSumKernel V D h, δ.val (A.proj f) = 0) →
          ∀ T : ∀ p : Regular φ, StableRepresentatives φ p,
          ∃! ε : (ArchIntegrals.stableSpace S V k T).supported Z,
            ε.val.comp (ArchIntegrals.stabilize S V k T) = (P δ).val)

#check AuxiliaryGeometricProjectionStatement

end Langlands.Stabilization.Local.WeightedReal
