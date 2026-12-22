import Langlands.Endoscopy.Global.LocalTests
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-! # Real Lie group interpretation of the local test condition -/

open Langlands.Global Langlands.Endoscopy.Global Langlands.Stabilization.Geometric
open scoped CategoryTheory.MonObj Manifold ContDiff

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

attribute [local instance] Component.pointTopology

/-- Local tests are continuous. At infinite places the condition before
central equivariance and support is ordinary smoothness and two-sided
compact finiteness on the given topological group. -/
def LocalTestRegularityStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
  (∀ (v : Place F) (H : LocalTestData v) (i : H.I) (f : H.Test),
    Continuous (fun x => H.eval i x f)) ∧
  (∀ (w : NumberField.InfinitePlace F) (C : Component (AtPlace F (.inl w))),
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
      (_ : ChartedSpace E C.points), LieGroup 𝓘(ℝ, E) ∞ C.points ∧
      ∀ (K : Subgroup C.points) (f : C.points → ℂ),
        f ∈ LocalTestData.smooth (.inl w) C K ↔
          ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f ∧ f ∈ LocalTestData.biFinite K)

end Langlands.Stabilization.Ordinary.Local
