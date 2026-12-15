import Langlands.Representation.RealReductive.CartanWallSwitchStatement

open Module
set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

namespace RealReductiveGroup.CartanRootFrame

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}
  (B : R.CartanRootFrame h)

/-- A gallery of chambers crossing every initially positive root once.
The two enumerations pair opposite roots in the chosen root basis. -/
structure Gallery (f : Dual ℝ (h →ₗ[ℝ] ℂ)) where
  n : ℕ
  order : Fin n ≃ {j // 0 < f (B.root j)}
  opposite : Fin n ≃ {j // f (B.root j) < 0}
  pair : ∀ i, B.root (opposite i).val = -B.root (order i).val
  chamber : ℕ → Dual ℝ (h →ₗ[ℝ] ℂ)
  wall : Fin n → Dual ℝ (h →ₗ[ℝ] ℂ)
  triple : ∀ i, B.RootTriple (order i).val
  start : chamber 0 = f
  finish : ∀ j, 0 < chamber n (B.root j) ↔ f (B.root j) < 0
  remaining : ∀ k (i : Fin n), 0 < chamber k (B.root (order i).val) ↔ k ≤ i.val
  crosses : ∀ i, B.Crosses (order i).val (chamber i.val) (wall i) (chamber (i.val + 1))

end RealReductiveGroup.CartanRootFrame

/-- Existence of an ordered sequence of single-root changes from a separating
functional to the chamber with the opposite positive roots. -/
def CartanRootGalleryStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup A G) : Prop :=
  ∀ h : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan h →
  ∀ (B : R.CartanRootFrame h) (f : Dual ℝ (h →ₗ[ℝ] ℂ)),
    Set.InjOn f (insert 0 (Set.range B.root)) → Nonempty (B.Gallery f)

end Langlands.RealReductive
