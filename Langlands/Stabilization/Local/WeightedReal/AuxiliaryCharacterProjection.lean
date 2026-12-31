import Langlands.Stabilization.Local.WeightedReal.AuxiliaryGeometricProjection
import Langlands.Stabilization.Local.WeightedReal.CharacterStableProjection

/-! # Stable lifting through the real auxiliary central projection -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.Analysis Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer Transfer.Archimedean
open scoped CategoryTheory.MonObj Manifold ContDiff Topology
  SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

set_option maxHeartbeats 2600000 in
/-- The character-eigenspace version of the stable image assertion in MW V.2.1 (6),
on the auxiliary invariant and stable quotients. -/
def AuxiliaryCharacterProjectionStatement : Prop :=
  Transfer.Archimedean.CentralAverageStatement.{0} →
  ∀ (h : Transfer.Archimedean.OrbitalStatement.{0})
    (H J G : GroupScheme (Spec (CommRingCat.of ℝ))) [IsAffine H.X.left] [IsAffine J.X.left]
    [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    [IsAffineHom H.X.hom] [IsAffineHom J.X.hom] (d : G ⟶ J), IsDerivedSubgroup d →
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [ChartedSpace V (rationalPoints J)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints J)]
      (θ : H ≅ H) (φ : J ≅ J) (E : Auxiliary θ φ) (S : StableData E), S.Coherent →
    ∀ (dc : Measure (rationalPoints E.C.toGrp)) [dc.IsHaarMeasure],
    let D := auxiliarySource S
    let A := realArchOrbital V D h
    let N := (rationalPoints.map d).range
    let k := ArchIntegrals.stable_converges S V h
    let B := ArchIntegrals.upstairs S V k
    let Y := fun x : rationalPoints H => {y | (rationalTwist θ).IsConjugate ⊤ x (E.project y)}
    let U := fun c : rationalPoints E.C.toGrp =>
      ArchIntegrals.Central.pull V (⟨E.includeCenter c, E.central _ c⟩ : centralPoints J)
    ∃ (L : rationalPoints E.C.toGrp →* Module.End ℂ (A.Q →L[ℂ] ℂ))
      (P : realGeom V D h →ₗ[ℂ] B.geometric Y),
      (∀ c δ f, L c δ (A.proj f) = δ (A.proj (U c f))) ∧
      (∀ (δ : realGeom V D h) (f : A.tests.Test) (g : B.tests.Test),
        (∀ y, g.val y = ∫ c, (S.χ c : ℂ) * f.val (E.includeCenter c * y) ∂dc) →
        (P δ).val (B.proj g) = ∫ c, (S.χ c : ℂ) * δ.val (A.proj (U c f)) ∂dc) ∧
      ∀ M : Submodule ℂ (A.Q →L[ℂ] ℂ), M ≤ realGeom V D h →
        (∀ c, ∀ δ ∈ M, L c δ ∈ M) → (M ≤ ⨆ x, M ⊓ characterFibre V D h N x) →
      ∀ δ : realGeom V D h, δ.val ∈ M →
        (P δ = 0 ↔ δ.val ∈ centralRelations M L S.χ⁻¹) ∧
        ∀ (T : ∀ p : Regular φ, StableRepresentatives φ p) (Z : Set (rationalPoints J)),
          (P δ).val ∈ B.supported Z →
          ((∃! ξ : (ArchIntegrals.stableSpace S V k T).supported Z,
            ξ.val.comp (ArchIntegrals.stabilize S V k T) = (P δ).val) ↔
          ∃ ε : realGeom V D h, ε.val ∈ M ∧ P ε = P δ ∧
            ∀ f ∈ regularSumKernel V D h, ε.val (A.proj f) = 0)

#check AuxiliaryCharacterProjectionStatement

end Langlands.Stabilization.Local.WeightedReal
