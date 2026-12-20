import Langlands.Group.GL.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Ultra

/-! # Fibers of twisted conjugation for an involution -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Polynomial

universe g h f k

/-- Near the identity an involutive twist cannot identify two fixed points
through an element outside the fixed group. The neighborhood is specified
by the roots in a faithful matrix representation. -/
def TwistedSeparationStatement : Prop :=
  ∀ {G : Type g} [Group G] {H : Type h} [Group H] (θ : MulAut G) (ι : H →* G) (V : Set H)
    {F : Type f} [Field F] (K : Type k) [NormedField K] [IsUltrametricDist K]
    [IsAlgClosed K] [Algebra F K] {n : ℕ} (ρ : G →* GeneralLinear n F),
    Function.Involutive θ → Function.Injective ι → (∀ g, θ g = g ↔ ∃ j, ι j = g) →
    Function.Injective ρ →
    (∀ m ∈ V, ∀ z : K, aeval z (ρ (ι m)).val.charpoly = 0 → ‖z - 1‖ < ‖(2 : K)‖) →
    (∀ m ∈ V, ∀ l ∈ V, ∀ g : G, g * ι l * (θ g)⁻¹ = ι m ↔
      ∃ j : H, ι j = g ∧ j⁻¹ * m * j = l) ∧
    (∀ x ∈ (Set.univ ×ˢ V : Set (G × H)), ∀ y ∈ (Set.univ ×ˢ V : Set (G × H)),
      x.1 * ι x.2 * (θ x.1)⁻¹ = y.1 * ι y.2 * (θ y.1)⁻¹ →
      ∃ j : H, (x.1 * ι j, j⁻¹ * x.2 * j) = y)

end Langlands.Endoscopy.Generic
