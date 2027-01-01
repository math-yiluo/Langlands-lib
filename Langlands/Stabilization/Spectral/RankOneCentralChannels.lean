import Langlands.Representation.RealReductive.InducedInfinitesimalCharacterStatement

/-! # Rank-one thresholds at fixed infinitesimal character -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive Langlands.Algebra.HarishChandra

namespace Langlands.Stabilization.Spectral

/-- For affine parameter lines with nonzero directions, off a finite set
of rates the infinitesimal character and radial eigenvalue together
determine the threshold and the rate up to sign. -/
def RankOneCentralChannelsStatement : Prop :=
  ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    [LieAlgebra.HasCentralRadical ℂ L] (H : LieSubalgebra ℂ L), IsSplitCartan H →
    ∀ (I : Type) [Fintype I] (x v : I → H →ₗ[ℂ] ℂ), (∀ i, v i ≠ 0) → ∀ q : I → ℂ,
      ∃ A : Finset ℂ, A.card ≤ 2 * Nat.card (absoluteWeylGroup H) * (Fintype.card I)^2 ∧
        ∀ (i j : I) (t u : ℂ), t ∉ A → q i - t^2 = q j - u^2 →
          ∀ χ, IsHarishChandraParameter H (x i + t • v i) χ →
            IsHarishChandraParameter H (x j + u • v j) χ → q i = q j ∧ (u = t ∨ u = -t)

end Langlands.Stabilization.Spectral
