import Langlands.Representation.RealReductive.IndexDensity

/-!
# The index density as a character times a determinant

For a Hermitian grading `𝔤_ℂ = 𝔨_ℂ ⊕ 𝔭⁺ ⊕ 𝔭⁻` of the pair of a linear real reductive group
and a finite-dimensional representation `σ_K` of `K` on `E`, the index density
`φ_E(k) = ∑_i (−1)^i tr(Λ^i Ad(k⁻¹)|_{𝔭⁻} ⊗ σ_K(k⁻¹))` equals
`tr σ_K(k⁻¹) · det(1 − Ad(k⁻¹) | 𝔭⁻)` on `K`. It is a class function on `K` and `K`-finite,
and it is continuous on `K` when the matrix coefficients of `σ_K` are. These are the
hypotheses of `RegularizedMeasureOrbitalStatement` on its density.
-/

noncomputable section

namespace Langlands.RealReductive

open Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **The index density.** Let `Hg` be a Hermitian grading of `R.harishChandraPair` and
`σ_K` a representation of `K = R.maximalCompact` on a finite-dimensional complex space `E`.
Then the index density `φ_E = R.indexDensity Hg σK` satisfies:
(a) `φ_E(k) = tr σ_K(k⁻¹) · det(1 − Ad(k⁻¹) | 𝔭⁻)` for every `k ∈ K`, where
`Hg.minusAd k⁻¹` is `Ad(k⁻¹)` restricted to `𝔭⁻` and the factor is the complex determinant
of `1 − Hg.minusAd k⁻¹` on `𝔭⁻`;
(b) if every matrix coefficient `k ↦ ℓ(σ_K(k) e)` is continuous, `φ_E` is continuous on `K`;
(c) `φ_E(k x k⁻¹) = φ_E(x)` for `k, x ∈ K`;
(d) the left translates `x ↦ φ_E(k x)`, `k ∈ K`, of `φ_E` restricted to `K` span a finitely
generated space of functions on `K`. -/
def IndexDensityStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ (Hg : HermitianGrading R.harishChandraPair) (E : Type w) [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (σK : Representation ℂ R.maximalCompact E),
    (∀ k : R.maximalCompact, R.indexDensity Hg σK (k : G) =
      LinearMap.trace ℂ E (σK k⁻¹) * LinearMap.det (1 - Hg.minusAd k⁻¹)) ∧
    ((∀ (e : E) (ℓ : E →ₗ[ℂ] ℂ), Continuous fun k : R.maximalCompact => ℓ (σK k e)) →
      Continuous fun k : R.maximalCompact => R.indexDensity Hg σK (k : G)) ∧
    (∀ k x : R.maximalCompact,
      R.indexDensity Hg σK ((k : G) * x * (k : G)⁻¹) = R.indexDensity Hg σK (x : G)) ∧
    (Submodule.span ℂ (Set.range fun k : R.maximalCompact =>
      fun x : R.maximalCompact => R.indexDensity Hg σK ((k : G) * x))).FG

end Langlands.RealReductive
