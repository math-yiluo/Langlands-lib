import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Basic.Real.Basic

open Module
set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- An ordering of a positive family of vectors, with intermediate chambers
and the separating walls. A wall vanishes on exactly the vector crossed. -/
structure OrderedRootWalls {V : Type u} [AddCommGroup V] [Module ℝ V]
    {ι : Type v} [Fintype ι] (a : ι → V) (f : Dual ℝ V) where
  order : Fin (Fintype.card ι) ≃ ι
  chamber : ℕ → Dual ℝ V
  wall : Fin (Fintype.card ι) → Dual ℝ V
  start : chamber 0 = f
  pos : ∀ k j, 0 < chamber k (a (order j)) ↔ k ≤ j.val
  neg : ∀ k j, chamber k (a (order j)) < 0 ↔ j.val < k
  wall_pos : ∀ i j, 0 < wall i (a (order j)) ↔ i < j
  wall_neg : ∀ i j, wall i (a (order j)) < 0 ↔ j < i
  wall_zero : ∀ i, wall i (a (order i)) = 0

/-- A finite family of distinct rays strictly positive on a functional admits
an ordered sequence of single wall crossings to the opposite chamber. -/
def OrderedRootWallsStatement (V : Type u) [AddCommGroup V] [Module ℝ V]
    (ι : Type v) [Fintype ι] : Prop :=
  ∀ (a : ι → V) (f : Dual ℝ V), (∀ i, 0 < f (a i)) →
    (∀ i j (r : ℝ), 0 < r → a i = r • a j → i = j) → Nonempty (OrderedRootWalls a f)

end Langlands.RealReductive
