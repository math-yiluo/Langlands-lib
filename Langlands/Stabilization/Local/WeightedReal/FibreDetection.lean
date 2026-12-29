import Langlands.Stabilization.Local.WeightedReal.DerivedCharacters

/-! # Detection of integrable coefficients on disjoint families of derived cosets -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter MeasureTheory
open Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer Transfer.Archimedean
open scoped CategoryTheory.MonObj Manifold ContDiff Topology Pointwise
  SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- A smooth multiplier with values between zero and one on the derived quotient. -/
def IsFibreWeight (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [Group X] [TopologicalSpace X] [ChartedSpace V X]
    (N : Subgroup X) (b : X → ℝ) : Prop :=
  ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ b ∧ (∀ y, b y ∈ Set.Icc 0 1) ∧
    ∀ y z, z ∈ leftFibre N y → b z = b y

/-- Pointwise detection by smooth fibre weights in the localization argument
for MW II.1.10 (5). The parameter space can be the real auxiliary centre. -/
def FibreDetectionStatement : Prop :=
  ∀ (G H : GroupScheme (Spec (CommRingCat.of ℝ))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    (d : H ⟶ G), IsConnectedReductive G → IsDerivedSubgroup d →
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
      (α : G ≅ G), GeometricallyInner α →
    let N := (rationalPoints.map d).range
    (∀ K : Set (rationalPoints G), IsCompact K →
      ∃ b : ℕ → rationalPoints G → ℝ, (∀ n, IsFibreWeight V N (b n)) ∧
        ∀ x, ∀ᶠ n in atTop, b n x = ((N : Set (rationalPoints G)) * K).indicator (fun _ => 1) x) ∧
    ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
      [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Y) [Measure.IsOpenPosMeasure ν]
      (I : Type) (s : Finset I) (a : I → Y → rationalPoints G) (F : I → Y → ℂ),
      (∀ i ∈ s, Continuous (a i) ∧ Continuous (F i) ∧ Integrable (F i) ν) →
      (∀ i ∈ s, ∀ j ∈ s, ∀ y z, a j z ∈ leftFibre N (a i y) → i = j ∧ F i y = F j z) →
      (∀ b, IsFibreWeight V N b → ∑ i ∈ s, ∫ y, (b (a i y) : ℂ) * F i y ∂ν = 0) →
      ∀ i ∈ s, ∀ y, F i y = 0

#check IsFibreWeight
#check FibreDetectionStatement

end Langlands.Stabilization.Local.WeightedReal
