import Langlands.Algebra.EnvelopingCharacterShift
import Langlands.Representation.RealReductive.InducedInfinitesimalCharacterStatement

/-! # Uniform affine parameters for shifted parabolic projections -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive Langlands.Algebra.HarishChandra
open Langlands.Algebra.EnvelopingCharacterShift

namespace Langlands.Stabilization.Spectral

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "Z" L:arg => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L)

/-- A finite projection to the Levi centre admits a list of ambient parameters
of size linear in the dimension of a test space, uniform over all shifts. -/
def LeviParameterLinesStatement : Prop :=
  ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    [LieAlgebra.HasCentralRadical ℂ L] (H : LieSubalgebra ℂ L), IsSplitCartan H →
    ∀ (M : Type) [LieRing M] [LieAlgebra ℂ M] (ι : M →ₗ⁅ℂ⁆ L) (X : H),
      (∀ χ : H → ℂ, LieModule.weightSpace L χ ≠ ⊥ → ∃ k : ℤ, χ X = k) →
      Function.Injective ι → LinearMap.range ι.toLinearMap = LinearMap.ker (LieAlgebra.ad ℂ L X) →
      ∃ (p : Z L →ₐ[ℂ] Z M) (s : H →ₗ[ℂ] M) (b : ℕ), p.Finite ∧ (∀ h, ι (s h) = (h : L)) ∧
        (∀ z : Z L, (z : U L) - UniversalEnvelopingAlgebra.lift ℂ
          ((UniversalEnvelopingAlgebra.ι ℂ).comp ι) (p z : U M) ∈
          generatorRightIdeal (positiveEigenSubmodule (X : L))) ∧
        ∀ (E : Type) [AddCommGroup E] [Module ℂ E] (σ : Z M →ₐ[ℂ] Module.End ℂ E)
          (W : Submodule ℂ E) [FiniteDimensional ℂ W],
          ∃ A : Finset (H →ₗ[ℂ] ℂ), A.card ≤ b * Module.finrank ℂ W ∧
            ∀ (μ : M →ₗ[ℂ] ℂ) (hμ : ∀ Y Y' : M, μ ⁅Y, Y'⁆ = 0), ∀ x ∈ W, x ≠ 0 →
              ∀ c : Z L → ℂ, (∀ z, σ (centerShift μ hμ (p z)) x = c z • x) →
                ∃ χ : Z L →ₐ[ℂ] ℂ, (∀ z, χ z = c z) ∧
                  ∃ a ∈ A, IsHarishChandraParameter H (a + μ.comp s) χ

end Langlands.Stabilization.Spectral
