import Langlands.Representation.RealReductive.CoordinateMinorStatement

open Module Langlands.LinearAlgebra.WeightedBasis
set_option autoImplicit false
namespace Langlands.RealReductive

universe u v w

/-- Split a basis into negative, positive and zero weights, replacing the
zero-weight basis. The Jacobian allows an isolated row or column for each
zero weight after removing the negative block. -/
def SplitFrameJacobianStatement (K : Type u) [Field K] (V : Type v) [AddCommGroup V]
    [Module K V] (ι : Type w) [Fintype ι] : Prop :=
  ∀ (α β γ : Type) [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (b : Basis ι K V) (w : ι → ℝ) (a : α ≃ {i // w i < 0}) (p : β ≃ {i // 0 < w i})
    (H : Submodule K V) (_ : H = supp b (fun i => w i = 0)) (c : Basis γ K H),
    ∃ C : Basis (α ⊕ β ⊕ γ) K V,
      (∀ i, C (.inl i) = b (a i).val) ∧
      (∀ j, C (.inr (.inl j)) = b (p j).val) ∧
      (∀ k, C (.inr (.inr k)) = c k) ∧
      ∀ (J : Module.End K V) (M : Matrix (α ⊕ β ⊕ γ) (α ⊕ β ⊕ γ) K),
        (∀ i j, M (.inl i) j = b.repr (J (proj b (fun l => w l < 0) (C j))) (a i).val) →
        (∀ k : γ, (∀ j : β ⊕ γ, j ≠ .inr k → M (.inr (.inr k)) (.inr j) = 0) ∨
          (∀ j : β ⊕ γ, j ≠ .inr k → M (.inr j) (.inr (.inr k)) = 0)) →
        M.det = coordinateMinor b (fun l => w l < 0) J * M.toBlocks₂₂.toBlocks₁₁.det *
          ∏ k, M (.inr (.inr k)) (.inr (.inr k))

end Langlands.RealReductive
