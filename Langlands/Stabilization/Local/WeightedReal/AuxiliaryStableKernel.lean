import Langlands.Stabilization.Local.WeightedReal.OrbitalCentralReduction
import Langlands.Endoscopy.SimultaneousTransfer.StableConvergence

/-! # Comparing the compact and auxiliary stable test kernels -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.Analysis Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer Transfer.Archimedean
open scoped CategoryTheory.MonObj Manifold ContDiff Topology Pointwise
  SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- The source chart upstairs with the same measures and trivial character. -/
def auxiliarySource {H J : GroupScheme (Spec (CommRingCat.of ℝ))}
    [IsAffine J.X.left] [LocallyOfFiniteType J.X.hom]
    {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ} (S : StableData E) : SourceData φ where
  toMeasures := S.toMeasures
  reductive := E.upstairs.isConnectedReductive
  finiteOrder := E.innerUp.finiteGeometricOuterOrder
  «ω» := 1
  continuous := continuous_const

/-- Vanishing of every regular stable sum of the auxiliary test upstairs. -/
def AuxiliaryRegularSumsVanish {H J : GroupScheme (Spec (CommRingCat.of ℝ))}
    [IsAffine H.X.left] [IsAffine J.X.left] [LocallyOfFiniteType J.X.hom]
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V (rationalPoints J)]
    {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ} (S : StableData E) (g : auxiliaryTests S V) : Prop :=
  ∀ (p : Regular φ) (T : StableRepresentatives φ p), stableOrbitalIntegral S p T g = 0

set_option maxHeartbeats 1800000 in
/-- Stable sums under central averaging and compact realization in the regular kernel. -/
def AuxiliaryStableKernelStatement : Prop :=
  ∀ (h : Transfer.Archimedean.OrbitalStatement.{0})
    (H J B : GroupScheme (Spec (CommRingCat.of ℝ))) [IsAffine H.X.left] [IsAffine J.X.left]
    [LocallyOfFiniteType J.X.hom] [IsAffineHom J.X.hom] (d : B ⟶ J), IsDerivedSubgroup d →
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [ChartedSpace V (rationalPoints J)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints J)]
      (θ : H ≅ H) (φ : J ≅ J) (E : Auxiliary θ φ) (S : StableData E)
      (dc : Measure (rationalPoints E.C.toGrp)) [dc.IsHaarMeasure]
      (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints J)) (g : auxiliaryTests S V),
      (∀ y, g.val y = ∫ c, (S.χ c : ℂ) * f.val (E.includeCenter c * y) ∂dc) →
    letI := Langlands.AlgebraicGeometry.PointTopology.rationalPoint_t2Space ℝ J
    let D := auxiliarySource S
    let L := fun c : rationalPoints E.C.toGrp =>
      ArchIntegrals.Central.pull V (⟨E.includeCenter c, E.central _ c⟩ : centralPoints J) f
    (∀ (p : Regular φ) (T : StableRepresentatives φ p),
      stableOrbitalIntegral S p T g =
        ∫ c, (S.χ c : ℂ) * ∑ q ∈ T.reps, realSourceForm V D q h (L c) ∂dc) ∧
    (S.Coherent → f ∈ regularSumKernel V D h → AuxiliaryRegularSumsVanish V S g) ∧
    (AuxiliaryRegularSumsVanish V S g → ∀ K : Set (rationalPoints J), IsCompact K →
      let U := ((rationalPoints.map d).range : Set (rationalPoints J)) * K
      ∃ u ∈ regularSumKernel V D h, Set.EqOn u.val g.val U ∧
        ∀ F : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints J) →ₗ[ℂ] ℂ,
          Continuous[testTopology V (rationalPoints J), _] F →
          (∀ v v', Set.EqOn v.val v'.val U → F v = F v') →
          F u = ∫ c, (S.χ c : ℂ) * F (L c) ∂dc)

#check auxiliarySource
#check AuxiliaryRegularSumsVanish
#check AuxiliaryStableKernelStatement

end Langlands.Stabilization.Local.WeightedReal
