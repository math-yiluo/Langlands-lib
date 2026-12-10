import Langlands.Representation.RealReductive.CasimirMultiplier
import Langlands.Representation.RealReductive.InfinitesimalCharacterFiniteLengthStatement
import Langlands.Representation.RealReductive.IntegratedOperator
import Langlands.Representation.RealReductive.KFiniteDistributionAlgebra
import Langlands.Shimura.Unitary.Involution

/-!
# Casimir multipliers on `R(𝔤, K)` and on bi-`K`-finite test functions

For a group `G` of the linear class, an invariant form `B` of Cartan type and an automorphism
`θ = 1` or `θ(g) = s(g)⁻¹` preserving `K` and `B`, every Casimir multiplier `α` acts on the
`K`-finite distributions supported on `K` and on the bi-`K`-finite test functions, producing
bi-`K`-finite test functions, multiplying the action on every admissible representation with
infinitesimal character `χ` by `H_h(χ(Ω))`, `Ω` the Casimir element of `B`, commuting with convolution by `R(𝔤, K)` and
with `θ_*`, with support in `K · exp(𝔭_r)` (Arthur 1983, Theorem III.4.2 and Corollaries 4.3,
4.4; Labesse 1991, Proposition 4).
-/

noncomputable section

namespace Langlands.RealReductive

open Langlands.Shimura MeasureTheory
open scoped Manifold ContDiff TensorProduct _root_.Topology

attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Casimir multipliers on `K`-finite distributions** (design item S11.0; Arthur 1983,
Theorem III.4.2, Corollaries 4.3 and 4.4; Labesse 1991, Proposition 4). Let `σ` be a smooth
automorphism of `G` preserving `K`, equal to the identity or to `g ↦ s(g)⁻¹` for an involution
`s` of `𝔸` commuting with `†`, with differential `D` (`σ(exp X) = exp(D X)`); let `B` be an
invariant form of Cartan type with `B(D X, D Y) = B(X, Y)`, `Y`, `s'` a basis adapted to `B`
and `Ω = ∑ₐ s'ₐ Yₐ²` its Casimir element (central), and `μ` a Haar measure on `G`. There are
linear maps `a ↦ a_α`, for every Casimir multiplier `α` (profile `h`, radius `r`), from
`R(𝔤, K)` and from the bi-`K`-finite test functions to the bi-`K`-finite test functions, such
that
(M1) for every admissible Hilbert representation `π` whose Harish-Chandra module has
infinitesimal character `χ`, `π(a_α) v = H_h(χ(Ω)) π(a) v` and `π(φ_α) v = H_h(χ(Ω)) π(φ) v`
for `v ∈ V_K` (`π(φ)` is `∫ φ(g) π(g) dμ(g)`);
(M2) `(b * a)_α = b * a_α`, `(a * b)_α = a_α * b` for `b ∈ R(𝔤, K)`, on both domains;
`(σ_* a)_α = σ_*(a_α)`; and `a_{α'} = Ω * a_α - w a_α` when
`H_{h'}(χ(Ω)) = (χ(Ω) - w) H_h(χ(Ω))` for every character `χ` of the centre of `U(𝔤_ℂ)`;
(M3) for `a ∈ R(𝔤, K)`, `a_α` has support in `K · exp(𝔭_r)`;
(M4) for every `w₀ ∈ ℂ` there are Casimir multipliers `α_j` with radii tending to `0` and
`H_{h_j}(χ(Ω)) = 1` for every character `χ` of the centre with `χ(Ω) = w₀`, such that `∫_G a_{α_j} B' dμ → ∫_K h B' dk` for every `K`-finite density
`h` on `K` (`a = h dk`) and every smooth `B'` on `G`. -/
def KFiniteMultiplierStatement (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)] : Prop :=
  ∀ σ : R.SmoothKAutomorphism,
    (σ.toMulEquiv = MulEquiv.refl G ∨ ∃ s : AlgebraInvolution ℝ 𝔸,
      (∀ a : 𝔸, s (R.dagger a) = R.dagger (s a)) ∧
      ∀ g : G, R.toUnits (σ.toMulEquiv g) = (s.units (R.toUnits g))⁻¹) →
  ∀ D : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra, (∀ X, σ.toMulEquiv (R.exp X) = R.exp (D X)) →
  ∀ B : R.CasimirForm, (∀ X Y, B.form (D X) (D Y) = B.form X Y) →
  ∀ {N : ℕ} (Y : Module.Basis (Fin N) ℝ R.lieAlgebra) (s' : Fin N → ℝ), B.IsAdaptedBasis Y s' →
  ∀ hΩ : R.casimir Y s' ∈ R.envelopingCenter,
  ∀ μ : Measure (⊤ : Subgroup G), μ.IsHaarMeasure →
  ∃ (M : CasimirMultiplier → R.kFiniteDistributionAlgebra →ₗ[ℂ] R.biKFiniteTestFunctions)
    (M' : CasimirMultiplier → R.biKFiniteTestFunctions →ₗ[ℂ] R.biKFiniteTestFunctions),
    -- (M1)
    (∀ (V : HilbertRepresentation.{v, w} G), IsAdmissibleLC V.action R.maximalCompact →
      ∀ (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R V.toFrechet))
        (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V.toFrechet)),
        IsHarishChandraModuleOf R V.toFrechet ρ dπ →
      ∀ χ : R.envelopingCenter →ₐ[ℂ] ℂ, HasSpecifiedInfinitesimalCharacter R dπ χ →
      ∀ α : CasimirMultiplier,
        (∀ (a : R.kFiniteDistributionAlgebra) (T : V.Space →L[ℂ] V.Space),
          HasIntegratedOperator V.action ⊤ μ (M α a : G → ℂ) T →
          ∀ (x : harishChandraSpace R V.toFrechet) (y : V.Space),
            R.IsDistributionActionValue V.action a (x : V.toFrechet.Space) y →
              T (x : V.toFrechet.Space) = α.transform (χ ⟨R.casimir Y s', hΩ⟩) • y) ∧
        (∀ (φ : R.biKFiniteTestFunctions) (T T' : V.Space →L[ℂ] V.Space),
          HasIntegratedOperator V.action ⊤ μ (φ : G → ℂ) T →
          HasIntegratedOperator V.action ⊤ μ (M' α φ : G → ℂ) T' →
          ∀ x : harishChandraSpace R V.toFrechet,
            T' (x : V.toFrechet.Space) =
              α.transform (χ ⟨R.casimir Y s', hΩ⟩) • T (x : V.toFrechet.Space))) ∧
    -- (M2)
    (∀ (α : CasimirMultiplier) (a b : R.kFiniteDistributionAlgebra),
      (M α (b * a) : G → ℂ) = R.leftConvolution b (M α a) ∧
      (M α (a * b) : G → ℂ) = R.rightConvolution (M α a) b) ∧
    (∀ (α : CasimirMultiplier) (b : R.kFiniteDistributionAlgebra)
      (φ ψ : R.biKFiniteTestFunctions),
      ((ψ : G → ℂ) = R.leftConvolution b φ →
        (M' α ψ : G → ℂ) = R.leftConvolution b (M' α φ)) ∧
      ((ψ : G → ℂ) = R.rightConvolution φ b →
        (M' α ψ : G → ℂ) = R.rightConvolution (M' α φ) b)) ∧
    (∀ (α : CasimirMultiplier) (a : R.kFiniteDistributionAlgebra),
      (M α (σ.distributionTransport a) : G → ℂ) = (M α a : G → ℂ) ∘ σ.toMulEquiv.symm) ∧
    (∀ (α : CasimirMultiplier) (φ ψ : R.biKFiniteTestFunctions),
      (ψ : G → ℂ) = (φ : G → ℂ) ∘ σ.toMulEquiv.symm →
        (M' α ψ : G → ℂ) = (M' α φ : G → ℂ) ∘ σ.toMulEquiv.symm) ∧
    (∀ (α α' : CasimirMultiplier) (w : ℂ),
      (∀ χ : R.envelopingCenter →ₐ[ℂ] ℂ, α'.transform (χ ⟨R.casimir Y s', hΩ⟩) =
        (χ ⟨R.casimir Y s', hΩ⟩ - w) * α.transform (χ ⟨R.casimir Y s', hΩ⟩)) →
      (∀ a : R.kFiniteDistributionAlgebra, (M α' a : G → ℂ) =
        R.leftConvolution (R.envelopingTestAction (R.casimir Y s')) (M α a) -
          w • (M α a : G → ℂ)) ∧
      (∀ φ : R.biKFiniteTestFunctions, (M' α' φ : G → ℂ) =
        R.leftConvolution (R.envelopingTestAction (R.casimir Y s')) (M' α φ) -
          w • (M' α φ : G → ℂ))) ∧
    -- (M3)
    (∀ (α : CasimirMultiplier) (a : R.kFiniteDistributionAlgebra),
      tsupport (M α a : G → ℂ) ⊆ R.cartanTube B α.radius) ∧
    -- (M4)
    ∀ w₀ : ℂ, ∃ α : ℕ → CasimirMultiplier,
      Filter.Tendsto (fun j => (α j).radius) Filter.atTop (𝓝 0) ∧
      (∀ j, ∀ χ : R.envelopingCenter →ₐ[ℂ] ℂ, χ ⟨R.casimir Y s', hΩ⟩ = w₀ →
        (α j).transform (χ ⟨R.casimir Y s', hΩ⟩) = 1) ∧
      ∀ h : G → ℂ, R.IsKFiniteDensity h →
      ∀ a : R.kFiniteDistributionAlgebra,
        (a : Module.End ℂ R.smoothTestFunctions) = R.densityOperator h →
      ∀ B' : G → ℂ,
        (letI := moduleNormedRing 𝔸
         letI := moduleNormedAlgebra 𝔸
         letI := R.expChartedSpace
         ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ B') →
        Filter.Tendsto
          (fun j => ∫ g : (⊤ : Subgroup G), (M (α j) a : G → ℂ) g * B' g ∂μ)
          Filter.atTop (𝓝 (∫ k, h k * B' k ∂R.maximalCompactHaar))

end Langlands.RealReductive
