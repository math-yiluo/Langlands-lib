import Langlands.Endoscopy.Generic.SliceDifferential

/-! # Uniform estimates for right translation in a chart -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open scoped _root_.Topology

universe g y f

/-- Right translation by `e (s • z)` adds `s • z` in coordinates up to
an error `s • u`, uniformly when either endpoint is near the identity. -/
def MixedChart (F : Type f) [Field F] [TopologicalSpace F]
    {Y : Type y} [AddCommGroup Y] [Module F Y] [TopologicalSpace Y]
    {G : Type g} [Group G] [TopologicalSpace G] (e : OpenPartialHomeomorph Y G) : Prop :=
  0 ∈ e.source ∧ e 0 = 1 ∧
    ∀ L : Set Y, IsCompact L → ∀ U ∈ 𝓝 (0 : Y),
      ∃ D ∈ 𝓝 (1 : G), ∃ V ∈ 𝓝 (0 : F), ∀ s : Fˣ, (s : F) ∈ V → ∀ z ∈ L,
        s • z ∈ e.source ∧ ∀ h : G, h ∈ D ∨ h * e (s • z) ∈ D →
          h ∈ e.target ∧ h * e (s • z) ∈ e.target ∧
          ∃ u ∈ U, e.symm (h * e (s • z)) = e.symm h + s • z + s • u

/-- Strict differentiability of the product gives the uniform estimate. -/
def MixedChartStatement : Prop :=
  ∀ {F : Type f} [NontriviallyNormedField F] {Y : Type y} [NormedAddCommGroup Y]
    [NormedSpace F Y] {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (e : OpenPartialHomeomorph Y G), Generic.ChartAddition F e → MixedChart F e

end Langlands.Endoscopy.Tempered
