import Langlands.Endoscopy.Generic.SliceDifferential

/-! # Uniform right translation in two charts -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open scoped _root_.Topology
universe g y f

/-- Tests are transported through `q` and translated by elements in `e`. -/
def MixedTranslation (F : Type f) [Field F] [TopologicalSpace F]
    {Y : Type y} [AddCommGroup Y] [Module F Y] [TopologicalSpace Y]
    {G : Type g} [Group G] [TopologicalSpace G] (q e : OpenPartialHomeomorph Y G) : Prop :=
  0 ∈ q.source ∧ q 0 = 1 ∧ 0 ∈ e.source ∧ e 0 = 1 ∧
    ∀ L : Set Y, IsCompact L → ∀ U ∈ 𝓝 (0 : Y),
      ∃ D ∈ 𝓝 (1 : G), ∃ V ∈ 𝓝 (0 : F), ∀ s : Fˣ, (s : F) ∈ V → ∀ z ∈ L,
        s • z ∈ e.source ∧ ∀ h : G, h ∈ D ∨ h * e (s • z) ∈ D →
          h ∈ q.target ∧ h * e (s • z) ∈ q.target ∧
          ∃ u ∈ U, q.symm (h * e (s • z)) = q.symm h + s • z + s • u

/-- The mixed differential estimate at zero implies uniform control at either endpoint. -/
def TwistedMixedStatement : Prop :=
  ∀ {F : Type f} [NontriviallyNormedField F] {Y : Type y} [NormedAddCommGroup Y]
    [NormedSpace F Y] {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (q e : OpenPartialHomeomorph Y G), 0 ∈ q.source → q 0 = 1 → 0 ∈ e.source → e 0 = 1 →
    HasStrictFDerivAt (fun p : Y × Y => q.symm (q p.1 * e p.2) - (p.1 + p.2))
      (0 : (Y × Y) →L[F] Y) 0 → MixedTranslation F q e

end Langlands.Endoscopy.Generic
