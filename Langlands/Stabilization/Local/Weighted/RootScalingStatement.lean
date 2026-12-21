import Langlands.Stabilization.Local.Weighted.RootScaling

/-! # Root systems obtained by scaling and by integral selection -/

open Classical Langlands.GMFamily
open scoped RealInnerProductSpace

universe u

namespace Langlands.Stabilization.Local.Weighted

/-- Root-theoretic assertions in MW II.1.8(1)–(3) and (5). -/
def RootScalingLaws : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (B : E → ℚ), IsRootSet R → AdmissibleB R B →
    Set.InjOn (scaledRoot B) (R : Set E) ∧
    IsRootSet (scaledRoots R B) ∧
    (∀ α ∈ R, let γ := scaledRoot B α
              (2 / ⟪γ, γ⟫) • γ = scaledCoroot B α) ∧
    (∀ S ⊆ R, IsRootSet S ↔ IsRootSet (scaledRoots S B)) ∧
    (∀ h : E, leviSpaceOf (scaledRoots R B) h = leviSpaceOf R h ∧
      posSet (scaledRoots R B) h = scaledRoots (posSet R h) B) ∧
    (∀ D : Submodule ℤ E, IsRootSet (selectedRoots R B D) ∧
      AdmissibleB (selectedRoots R B D) B) ∧
    (∀ (a : Submodule ℝ E) (β : a), IsRootSet (multipleRootsB R B a β) ∧
      AdmissibleB (multipleRootsB R B a β) B ∧
      (∀ α ∈ R, restrictedRoot a α = 0 → α ∈ multipleRootsB R B a β))

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.RootScalingLaws
