import Langlands.Geometry.FormalGroup.CartierSeriesLimits
import Mathlib.RingTheory.WittVector.Basic

/-! # Partial sums of Witt vectors over Cartier series -/

noncomputable section
set_option autoImplicit false
namespace Langlands.DieudonneCovectors.CartierSeries

universe u

/-- Partial Witt sums of a null family are themselves represented by a series family. -/
def WittSumsStatement (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] : Prop :=
  ∀ x : WittVector p (Family p R), WittVector.map (limit p R).toRingHom x = 0 →
    ∃ y : WittVector p (Family p R), ∀ n : ℕ,
      WittVector.map (evaluate p R n).toRingHom y =
        ∑ i ∈ Finset.range n, WittVector.map (evaluate p R i).toRingHom x

end Langlands.DieudonneCovectors.CartierSeries
