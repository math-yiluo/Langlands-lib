import Langlands.Endoscopy.Tempered.ShellDescentStatement

/-! # Decreasing averages from first-order orbit directions -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open Filter HarmonicAnalysis HarmonicAnalysis.UnitConjugation

universe g

/-- Displacements of a sequence approaching the identity, scaled by the
inverse powers of `p`, tend to `u` as the base point tends to `z`. -/
def OrbitDirection (G : Type g) [Group G] [TopologicalSpace G]
    {F : Type} [Field F] {Y : Type} [AddCommGroup Y] [Module F Y] [TopologicalSpace Y]
    [MulAction G Y] (p : Fˣ) (z u : Y) : Prop :=
  ∃ k : ℕ → G, Tendsto k atTop (𝓝 1) ∧
    Tendsto (fun q : ℕ × Y => (p ^ (q.1 + 1))⁻¹ • (k q.1 • q.2 - q.2))
      (atTop ×ˢ 𝓝 z) (𝓝 u)

/-- For every direction of the cone on the compact shell, contract its
center and realize all the resulting inverse lattice shifts modulo the
lattice by first-order orbit directions. -/
def TangentAverageStatement : Prop :=
  ∀ {F : Type} [Field F] [TopologicalSpace F] {Y : Type} [AddCommGroup Y]
    [Module F Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] [ContinuousSMul F Y]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MulAction G Y] [ContinuousSMul G Y] [SMulCommClass G F Y]
    (p : Fˣ) (N A : Set Y) (L : AddSubgroup Y) (ho : IsOpen (L : Set Y))
    (hc : IsCompact (L : Set Y)),
    Tendsto (fun h : ℕ => (p : F) ^ h) atTop (𝓝 0) → IsOpen A →
    (∀ (g : G) (x y : Y), g • (x + y) = g • x + g • y) →
    (∀ z ∈ A \ (Homeomorph.smul p '' A), z ∈ N →
      ∃ g : G, p⁻¹ • g • z ∈ A ∧
        ∀ r ∈ L, ∃ u : Y, u - g⁻¹ • r ∈ L ∧ OrbitDirection G p z u) →
    ShellAverages G p N A L ho hc

end Langlands.Endoscopy.Tempered
