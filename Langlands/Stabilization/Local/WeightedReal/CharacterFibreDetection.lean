import Langlands.Stabilization.Local.WeightedReal.FibreDetection

/-! # Detection of compactly supported coefficients by affine characters -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter MeasureTheory
open Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer Transfer.Archimedean
open scoped CategoryTheory.MonObj Manifold ContDiff Topology Pointwise
  SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- The character version of derived coset detection for the argument of
MW V.2.1 (6). Each family of parameters carries a compactly supported
coefficient constant on the fibres of the map to derived cosets. -/
def CharacterFibreDetectionStatement : Prop :=
  ∀ (G H : GroupScheme (Spec (CommRingCat.of ℝ))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    (d : H ⟶ G), IsConnectedReductive G → IsDerivedSubgroup d →
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
      (α : G ≅ G), GeometricallyInner α →
    let N := (rationalPoints.map d).range
    ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
      [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Y) [Measure.IsOpenPosMeasure ν]
      (I : Type) (s : Finset I) (a : I → Y → rationalPoints G) (F : I → Y → ℂ),
      (∀ i ∈ s, Continuous (a i) ∧ Continuous (F i) ∧ HasCompactSupport (F i) ∧
        Integrable (F i) ν) →
      (∀ i ∈ s, ∀ j ∈ s, ∀ y z, a j z ∈ leftFibre N (a i y) → i = j ∧ F i y = F j z) →
      (∀ χ : rationalPoints G →* ℂˣ,
        ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ (fun x => (χ x : ℂ)) →
        (∀ x y, χ ((rationalTwist α).conj x y) = χ y) →
        (∀ x y, y ∈ leftFibre N x → χ y = χ x) →
        ∑ i ∈ s, ∫ y, (χ (a i y) : ℂ) * F i y ∂ν = 0) →
      ∀ i ∈ s, ∀ y, F i y = 0

#check CharacterFibreDetectionStatement

end Langlands.Stabilization.Local.WeightedReal
