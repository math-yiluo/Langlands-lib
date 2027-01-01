import Langlands.HarmonicAnalysis.HarishChandraSchwartz.Height
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Coordinates on the span of a parabolic line orbit -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open HarishChandraSchwartz Matrix
universe u v

/-- On the span of the orbit of a coordinate vector one may choose integral
coordinates for a given compact subgroup, retaining only active rows of
the ambient representation in the inclusion matrix. -/
def OrbitMatricesStatement : Prop :=
  ∀ {F : Type u} [NormedField F] {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : Γ →* GL ι F),
    Continuous (fun g => (ρ g).val) → ∀ (K : Subgroup Γ), IsCompact (K : Set Γ) →
    ∀ j : ι, ∃ (n : ℕ) (σ : Γ →* GL (Fin (n + 1)) F)
      (U : Matrix ι (Fin (n + 1)) F) (V : Matrix (Fin (n + 1)) ι F),
      Continuous (fun g => (σ g).val) ∧ (∀ k ∈ K, glNorm (σ k) ≤ 1) ∧
      V * U = 1 ∧ (∀ g, U * (σ g).val = (ρ g).val * U) ∧
      (∀ g, (σ g).val = V * (ρ g).val * U) ∧
      LinearMap.range U.mulVecLin = Submodule.span F (Set.range fun g => (ρ g).val.col j) ∧
      (U * V) *ᵥ Pi.single j 1 = Pi.single j 1 ∧
      ∀ r s, U r s ≠ 0 → ∃ g, (ρ g).val r j ≠ 0

end Langlands.Endoscopy.LieTrace
