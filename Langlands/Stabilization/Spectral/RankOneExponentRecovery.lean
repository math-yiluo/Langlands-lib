import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Complex.Basic

/-! # Recovery of chamber exponents from rank-one values -/

noncomputable section
open scoped RealInnerProductSpace

namespace Langlands.Stabilization.Spectral

/-- For each direction on which the real part is nonnegative, one can detect
that direction by a listed scalar value or transport the form and the
direction together, increasing the height by at least the distance moved. -/
def IsRankOneExponentSystem {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (N : Finset E) (G : Finset (E ≃ₗᵢ[ℝ] E)) (h : E →L[ℝ] ℝ)
    (A : Finset ℂ) (S : Submodule ℝ E → Set (E →ₗ[ℝ] ℂ)) : Prop :=
  ∀ V, ∀ f ∈ S V, ∀ u ∈ V, u ≠ 0 → 0 ≤ (f u).re →
    (∃ n ∈ N, n ∈ V ∧ ⟪n, u⟫ ≠ 0 ∧ f n ∈ A) ∨
      ∃ g ∈ G, h u < h (g u) ∧ dist u (g u) ≤ h (g u) - h u ∧
        ∃ W, ∃ f' ∈ S W, (∀ x, g x ∈ W ↔ x ∈ V) ∧ ∀ x ∈ V, f' (g x) = f x

/-- Polynomial bound for the number of distinct restrictions of exponents,
with degree fixed before the list of rank-one values and the exponent sets. -/
def RankOneExponentRecoveryStatement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (N : Finset E) (G : Finset (E ≃ₗᵢ[ℝ] E)) (h : E →L[ℝ] ℝ) (V : Submodule ℝ E),
    ∃ k : ℕ, ∀ (A : Finset ℂ) (S : Submodule ℝ E → Set (E →ₗ[ℝ] ℂ)),
      IsRankOneExponentSystem N G h A S →
      ∃ P : Finset (V →ₗ[ℝ] ℂ), P.card ≤ (A.card + 1) ^ k ∧
        ∀ f ∈ S V, f.domRestrict V ∈ P

end Langlands.Stabilization.Spectral
