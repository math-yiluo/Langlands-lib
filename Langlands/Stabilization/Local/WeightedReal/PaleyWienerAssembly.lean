import Langlands.Stabilization.Local.WeightedReal.PaleyWienerLift
import Langlands.Endoscopy.Archimedean.WeylTruncation
import Langlands.Endoscopy.Archimedean.LiftTwist

/-! # Assembling the Weyl-invariant family of MW V.1.2 -/

noncomputable section

open Langlands.Analysis Langlands.Endoscopy.Archimedean.PW
open scoped Manifold ContDiff

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

variable {L : Type*} {I : L → Type*} (P : ∀ a, Data (I a))

/-- The Levi, elliptic index and unitary twist of an evaluation. -/
abbrev AxisPoint := Σ a, Σ e : I a, ↥(imaginary ((P a).dim e))

/-- Restriction of all the Levi families to unitary twists. -/
def axisValues : Levi.Families P →ₗ[ℂ] (AxisPoint P → ℂ) where
  toFun g y := (P y.1).read (g y.1) y.2.1 y.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- On each unitary coordinate, the same finite row computes the Weyl action
and fixes the prescribed scalar values. -/
def AxisSymmetry {W : Type*} [Group W]
    (ρ : W →* (Levi.Families P ≃L[ℂ] Levi.Families P))
    {U : Type*} (v : U → AxisPoint P → ℂ) : Prop :=
  ∀ (σ : W) (y : AxisPoint P), ∃ c : AxisPoint P →₀ ℂ,
    (∀ g, axisValues P (ρ σ g) y = c.sum fun z b => b * axisValues P g z) ∧
    ∀ f, v f y = c.sum fun z b => b * v f z

/-- MW V.1.2, pp. 472–473. The entire extensions and their radii can be
chosen separately for every Levi and compact support. -/
def PaleyWienerAssemblyStatement : Prop :=
  ∀ (L : Type*) (I : L → Type*) (P : ∀ a, Data (I a)) (W : Type*) [Group W]
    (ρ : W →* (Levi.Families P ≃L[ℂ] Levi.Families P))
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (X : Type*) [TopologicalSpace X] [T2Space X] [ChartedSpace V X]
    [IsManifold 𝓘(ℝ, V) ∞ X] (v : ManifoldTestFunction 𝓘(ℝ, V) X → AxisPoint P → ℂ),
    letI := testTopology V X
    (∀ (K : Set X), IsCompact K → ∀ a, ∃ (r : Radius) (F : testsOn V K →ₗ[ℂ] (P a).Family),
      EllipticEstimates (P a) r (U := ↥(testsOn V K)) F ∧
      ∀ f e (t : imaginary ((P a).dim e)), F f e t = v f.val ⟨a, e, t⟩) →
    AxisSymmetry P ρ v →
    ∃! T : ManifoldTestFunction 𝓘(ℝ, V) X →L[ℂ] ↥(Levi.fixed P ρ),
      ∀ f, axisValues P (T f).val = v f

end Langlands.Stabilization.Local.WeightedReal
