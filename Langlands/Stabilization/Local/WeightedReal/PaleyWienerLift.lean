import Langlands.Stabilization.Local.WeightedReal.AlmostCompact
import Langlands.Endoscopy.Archimedean.PaleyWienerSpace

/-! # From the two elliptic estimates to continuity into Paley–Wiener space -/

noncomputable section

open Langlands.Analysis Langlands.Endoscopy.Archimedean.PW
open scoped Manifold ContDiff

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- Compact smooth tests with support contained in `K`. -/
def testsOn (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type*} [TopologicalSpace X] [ChartedSpace V X] (K : Set X) :
    Submodule ℂ (ManifoldTestFunction 𝓘(ℝ, V) X) where
  carrier := {f | ∀ x ∉ K, f.val x = 0}
  zero_mem' _ _ := rfl
  add_mem' := by
    intro f g hf hg x hx
    change f.val x + g.val x = 0
    rw [hf x hx, hg x hx, add_zero]
  smul_mem' := by
    intro c f hf x hx
    change c • f.val x = 0
    rw [hf x hx, smul_zero]

/-- MW V.1.2 (1)–(2) for a linear family on a fixed support space.
The radius is independent of the test and the index. Only the imaginary
estimate uses a common continuous seminorm. -/
def EllipticEstimates {E : Type*} (P : Data E) (r : Radius)
    {U : Type*} [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
    (F : U →ₗ[ℂ] P.Family) : Prop :=
  (∀ f e, Differentiable ℂ (F f e)) ∧
  (∀ f e (N : ℕ), 0 < N → SliceBound r N (F f e)) ∧
  ∀ N : ℕ, 0 < N → ∃ q : Seminorm ℂ U, Continuous q ∧
    ∀ f e w, realPart w = 0 →
      (1 + (P.size e : ℝ) + ‖w‖) ^ N * ‖F f e w‖ ≤ q f

/-- The continuity argument of MW V.1.2, p. 472, and passage from fixed
supports to the full test space, p. 473. -/
def PaleyWienerLiftStatement : Prop :=
  ImaginaryAxisBoundStatement →
  ∀ (E : Type*) (P : Data E) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (X : Type*) [TopologicalSpace X] [T2Space X]
    [ChartedSpace V X] [IsManifold 𝓘(ℝ, V) ∞ X]
    (F : ManifoldTestFunction 𝓘(ℝ, V) X →ₗ[ℂ] P.Family),
    letI := testTopology V X
    (∀ K : Set X, IsCompact K → ∃ r,
      EllipticEstimates P r (U := ↥(testsOn V K)) (F.comp (testsOn V K).subtype)) →
    ∃! L : ManifoldTestFunction 𝓘(ℝ, V) X →ₗ[ℂ] P.Space,
      Continuous L ∧ P.read.comp L = F ∧
      ∀ (K : Set X) (r : Radius), IsCompact K →
        EllipticEstimates P r (U := ↥(testsOn V K)) (F.comp (testsOn V K).subtype) →
        ∃ T : testsOn V K →ₗ[ℂ] P.Stage r, Continuous T ∧
          (P.incl r).comp T = L.comp (testsOn V K).subtype

end Langlands.Stabilization.Local.WeightedReal
