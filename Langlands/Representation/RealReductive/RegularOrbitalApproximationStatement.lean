import Langlands.Representation.RealReductive.Induction
import Langlands.Representation.RealReductive.InnerType
import Langlands.Representation.RealReductive.OrbitalIntegral
import Langlands.Representation.RealReductive.Pair
import Langlands.Representation.RealReductive.Regular

/-!
# Smooth invariant approximations of a regular orbital integral

For a topologically connected group `G = 𝐆(ℝ)` of real points of a connected reductive group
with `⁰G = G` and a compact Cartan subgroup, the orbital integral at a regular `γ` is a limit of
integrals against smooth functions `ϕ_n` that annihilate the test functions whose regular
orbital integrals vanish; on central functions on `K`, the integrals against `ϕ_n` tend to `0`
if `γ` is not elliptic, and to `φ(γ) / (m · det(1 − Ad(γ) | 𝔭))` if `γ ∈ K` (Clozel–Labesse
2011, Theorem 2.2 and its proof, for `θ = 1`).
-/

noncomputable section

namespace Langlands.RealReductive

open Langlands.LinearLieGroup MeasureTheory
open scoped Manifold ContDiff _root_.Topology

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

set_option autoImplicit false

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Smooth invariant approximations of a regular orbital integral** (Clozel–Labesse 2011,
Theorem 2.2 and its proof, for `θ = 1`). Let `G = 𝐆(ℝ)` be the real points of a connected
reductive group over `ℝ` (`R.IsConnectedRealPoints`), connected as a topological space, with
`⁰G = G` and with an elliptic regular element. Let `μ` be a Haar measure on `⁰G = G`, `γ` a
regular element and `m` orbital measure data at `γ`. There are smooth functions `ϕ_n` on `G`
such that
(i) `∫_G F ϕ_n dμ = 0` for every `n` and every smooth, compactly supported `F` whose orbital
integrals at all regular elements vanish;
(ii) `∫_G F ϕ_n dμ → O_γ(F)` (orbital integral for `m`) for every smooth, compactly
supported `F`;
(iii) for every `φ` continuous on `K` and invariant under conjugation by `K` on `K`, with `dk`
the Haar measure of `K` of total mass one: if `γ` is not elliptic regular, then
`∫_K φ ϕ_n dk → 0`; if `γ = k ∈ K`, then
`m(Z) · det(1 − Ad(k) | 𝔭) · ∫_K φ ϕ_n dk → φ(k)`, `m(Z)` the total mass of the centralizer
measure of `m`.

The functions are `ϕ_n(x t x⁻¹) = β_n(t) / |D(t)|` on the conjugates of a small neighbourhood
of `γ` in its Cartan subgroup `T`, `β_n` an approximate identity at `γ` on `T` and `D` the
Weyl discriminant, and `0` elsewhere; the Weyl integration formula gives
`∫_G F ϕ_n dμ = c ∫_T β_n(t) O_t(F) dt`, whence (i), and (ii) by continuity of `t ↦ O_t(F)`
on the regular set. For (iii), a non-elliptic regular `γ` has no conjugate in `K` near it,
and at `γ ∈ K` the Weyl integration formulas of `G` and of `K` along the compact Cartan
subgroup `T ⊆ K` compare through `|D_G(t)| / |D_K(t)| = det(1 − Ad(t) | 𝔭)`. The determinant
is written as the determinant on `𝔤` of `1 − Ad(k) ∘ P`, `P` the projection onto `𝔭` along
`𝔨`. -/
def RegularOrbitalApproximationStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.IsConnectedRealPoints → ConnectedSpace G → R.zeroGroup = ⊤ →
  (∃ γ : G, R.IsEllipticRegular γ) →
  ∀ (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
  ∀ (γ : R.zeroGroup), R.IsRegular (γ : G) → ∀ m : OrbitalMeasureData μ γ,
  ∃ ϕ : ℕ → G → ℂ,
    (∀ n, letI := moduleNormedRing 𝔸
      letI := moduleNormedAlgebra 𝔸
      letI := R.expChartedSpace
      ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ (ϕ n)) ∧
    -- (i)
    (∀ F : G → ℂ,
      (letI := moduleNormedRing 𝔸
       letI := moduleNormedAlgebra 𝔸
       letI := R.expChartedSpace
       ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ F) →
      HasCompactSupport F →
      (∀ δ : R.zeroGroup, R.IsRegular (δ : G) →
        ∀ m' : OrbitalMeasureData μ δ, orbitalIntegralOn m' (fun x : R.zeroGroup => F x) = 0) →
      ∀ n, ∫ x : R.zeroGroup, F x * ϕ n x ∂μ = 0) ∧
    -- (ii)
    (∀ F : G → ℂ,
      (letI := moduleNormedRing 𝔸
       letI := moduleNormedAlgebra 𝔸
       letI := R.expChartedSpace
       ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ F) →
      HasCompactSupport F →
      Filter.Tendsto (fun n => ∫ x : R.zeroGroup, F x * ϕ n x ∂μ) Filter.atTop
        (𝓝 (orbitalIntegralOn m (fun x : R.zeroGroup => F x)))) ∧
    -- (iii)
    ∀ φ : G → ℂ, Continuous (fun k : R.maximalCompact => φ k) →
      (∀ k x : R.maximalCompact, φ ((k : G) * x * (k : G)⁻¹) = φ x) →
      (¬ R.IsEllipticRegular (γ : G) →
        Filter.Tendsto (fun n => ∫ k, φ k * ϕ n k ∂R.maximalCompactHaar) Filter.atTop (𝓝 0)) ∧
      ∀ k : R.maximalCompact, (k : G) = γ →
        Filter.Tendsto (fun n =>
          (((m.centralizer Set.univ).toReal *
              LinearMap.det ((1 : Module.End ℝ R.lieAlgebra) -
                (R.maximalCompactAdjoint k).toLinearMap ∘ₗ
                  (R.pSpace.subtype ∘ₗ
                    Submodule.projectionOnto R.pSpace R.realKAlgebra.toSubmodule
                      R.isCompl_realKAlgebra_pSpace.symm)) : ℝ) : ℂ) *
            ∫ k', φ k' * ϕ n k' ∂R.maximalCompactHaar) Filter.atTop (𝓝 (φ k))

end Langlands.RealReductive
