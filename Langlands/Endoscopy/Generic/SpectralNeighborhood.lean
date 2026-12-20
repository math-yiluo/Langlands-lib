import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Topology.Instances.Matrix

/-! # Invariant neighborhoods with small characteristic roots -/

noncomputable section
open Polynomial
namespace Langlands.Endoscopy.Generic
universe h f k n

/-- A continuous matrix representation admits a clopen conjugation-invariant
neighborhood of the unipotent locus controlling all characteristic roots. -/
def SpectralNeighborhoodStatement : Prop :=
  ∀ {H : Type h} [Group H] [TopologicalSpace H]
    {F : Type f} [NormedField F] [IsUltrametricDist F]
    {ι : Type n} [Fintype ι] [DecidableEq ι] (ρ : H →* Matrix ι ι F),
    Continuous ρ → ∀ ε : ℝ, 0 < ε →
    ∃ V : Set H, IsClopen V ∧ (∀ j m : H, j⁻¹ * m * j ∈ V ↔ m ∈ V) ∧ 1 ∈ V ∧
      (∀ m, IsNilpotent (ρ m - 1) → m ∈ V) ∧
      ∀ (K : Type k) [NormedField K] [IsUltrametricDist K] [NormedAlgebra F K],
        ∀ m ∈ V, ∀ z : K, aeval z (ρ m).charpoly = 0 → ‖z - 1‖ < ε

end Langlands.Endoscopy.Generic
