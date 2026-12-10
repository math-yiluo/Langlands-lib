import Langlands.Representation.RealReductive.FiniteCover
import Langlands.Representation.RealReductive.Representation
import Mathlib.Analysis.Complex.Circle
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! # Square-integrable representations under a finite central product -/

open MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w s

/-- Let a finite central covering `p : D × T → G` be injective on `D`, with `T`
abelian. Suppose that characters of the projection of the kernel to `T` extend
continuously to `T`. Square-integrable irreducible unitary representations exist
on `G` exactly when they exist on `D`, for measures related by pushforward of
product with a probability measure on `T`. -/
def FiniteCentralProductSquareIntegrableStatement : Prop :=
  ∀ (D : Type u) [Group D] [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D]
    (T : Type v) [CommGroup T] [TopologicalSpace T] [MeasurableSpace T]
    (G : Type w) [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    (p : D × T →* G), IsFiniteCentralCover p → Function.Injective (fun d => p (d, 1)) →
      Measurable p →
      (let F := ((MonoidHom.snd D T).comp p.ker.subtype).range
       ∀ χ : F →* Circle, ∃ ψ : T →ₜ* Circle, ψ.toMonoidHom.comp F.subtype = χ) →
      ∀ (ν : Measure D) (τ : Measure T) (μ : Measure G), IsProbabilityMeasure τ →
        (ν.prod τ).map p = μ →
        ((∃ π : HilbertRepresentation.{w, s} G, π.IsIrreducible ∧ π.IsUnitary ∧
          ∀ x y, MemLp (fun g => ⟪x, π.action g y⟫_ℂ) 2 μ) ↔
          (∃ σ : HilbertRepresentation.{u, s} D, σ.IsIrreducible ∧ σ.IsUnitary ∧
            ∀ x y, MemLp (fun d => ⟪x, σ.action d y⟫_ℂ) 2 ν))

end Langlands.RealReductive
