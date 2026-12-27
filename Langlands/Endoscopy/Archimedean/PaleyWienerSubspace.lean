import Langlands.Endoscopy.Archimedean.PaleyWienerExtension

/-! # Extension from a complexified real parameter subspace -/

noncomputable section
namespace Langlands.Endoscopy.Archimedean.PW

open scoped NNReal
universe u

/-- Scalar Paley–Wiener estimates on a subspace in the ambient metric. -/
def IsSliceOn {n : ℕ} (D : Submodule ℂ (Parameter n)) (r : ℝ) (f : D → ℂ) : Prop :=
  Differentiable ℂ f ∧ ∀ N : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ x : D, weight r 0 N x.val * ‖f x‖ ≤ B

/-- Linear extension with a uniform estimate at every degree and the
resulting existence of invariant extensions. -/
def PaleyWienerSubspaceStatement : Prop :=
  ∀ (n : ℕ) (r s : ℝ), 0 ≤ r → r < s →
    (∃ C : ℕ → ℝ, (∀ N, 0 ≤ C N) ∧
      ∀ D : Submodule ℂ (Parameter n), Set.MapsTo (realPart (n := n)) D D →
        ∃ E : (D → ℂ) →ₗ[ℂ] (Parameter n → ℂ),
          (∀ f (x : D), E f x = f x) ∧
          (∀ f, Differentiable ℂ f → Differentiable ℂ (E f)) ∧
          ∀ (N : ℕ) (d : ℝ≥0) (f : D → ℂ) (B : ℝ),
            (∀ x : D, weight r d N x.val * ‖f x‖ ≤ B) →
              ∀ z, weight s d N z * ‖E f z‖ ≤ C N * B) ∧
    ∀ (W : Type u) [Group W] [Fintype W] (A : ReflectionAction n W)
      (m : ℕ) (_ : A.OrbitKernel m) (H : Subgroup W) (D : Submodule ℂ (Parameter n)),
      Set.MapsTo (realPart (n := n)) D D → (∀ h ∈ H, Set.MapsTo (A.act h) D D) →
      A.LiftsPolynomials H D → ∀ f : D → ℂ, IsSliceOn D r f →
        (∀ h ∈ H, ∀ x y : D, A.act h x = y.val → f y = f x) →
        ∃ g, IsSlice s g ∧ A.Invariant g ∧ ∀ x : D, g x = f x

end Langlands.Endoscopy.Archimedean.PW
