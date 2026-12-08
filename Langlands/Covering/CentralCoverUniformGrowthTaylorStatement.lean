import Langlands.Covering.CentralCoverUniformGrowthFrechetInstances

/-!
# Taylor coefficients in the Fréchet spaces of uniform moderate growth on a covering

Bernstein–Lapid, §7.1, show that for a fixed exponent `R` and a fixed open compact level `L` the
smooth right `L`-invariant functions of uniform moderate growth on `G(F) \ G(𝔸)` form a Fréchet
space (and take the inductive limit when the level varies). On a finite central covering
`π : E → G(𝔸)` the analogue at fixed `R` and fixed finite-level `L` is `UniformGrowthFrechetSpace`.
This module states the consequence of the compact-hull property of §3.1 used for holomorphic
families: a weakly holomorphic curve has its Taylor coefficients in the space, read by every
continuous linear form.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.Global
open Langlands.Automorphic.GroupSchemeFunctions (AdelicDifferentialCommutator)

/-- Taylor coefficients of weakly holomorphic curves in the spaces of uniform moderate growth on a
finite central covering. Let `f : ℂ → 𝔉^R_L` be weakly holomorphic on an open set `U ⊆ ℂ`: every
continuous linear form `ℓ` makes `t ↦ ℓ (f t)` complex differentiable on `U`. Then for every
`n` and every `z ∈ U` there is `w ∈ 𝔉^R_L` with `ℓ w` equal to the `n`-th derivative of
`t ↦ ℓ (f t)` at `z`, for every continuous linear form `ℓ`. -/
def CoverUniformGrowthTaylorStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {N d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth)
    (rho : Langlands.GroupScheme.MatrixRepresentation G (Fin N)) (hN : 0 < N)
    (hrho : Langlands.GroupScheme.IsClosedSubgroup rho)
    (π : E →* AdelicGroupPoints F G) (σ : AdelicGroupPoints.rationalSubgroup F G →* E)
    (R : ℝ) (L : Subgroup E),
    IsFiniteCentralCovering π → IsFiniteLevelSubgroup π L →
    ∀ (U : Set ℂ) (f : ℂ → UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L),
      IsOpen U →
      (∀ ℓ : UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L →L[ℂ] ℂ,
        DifferentiableOn ℂ (fun t => ℓ (f t)) U) →
      ∀ (n : ℕ), ∀ z ∈ U,
        ∃ w : UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L,
          ∀ ℓ : UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L →L[ℂ] ℂ,
            ℓ w = iteratedDeriv n (fun t => ℓ (f t)) z

end Langlands.Covering.CentralCover
