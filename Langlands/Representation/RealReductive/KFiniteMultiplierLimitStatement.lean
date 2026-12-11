import Langlands.Representation.RealReductive.KFiniteMultiplierStatement

/-!
# Casimir multipliers tending to the identity

For a group `G` of the linear class of inner type and an invariant form `B` of Cartan type,
there are a sequence of Casimir multipliers `α_j` and the linear maps `a ↦ a_α` of
`KFiniteMultiplierStatement` (on the `K`-finite distributions supported on `K` and on the
bi-`K`-finite test functions) such that `a_{α_j} → a` as distributions, both for a `K`-finite
density `a = h dk` on `K` and for a bi-`K`-finite test function `a = φ` (Arthur 1983,
Theorem III.4.1, Theorem III.4.2 and Corollary III.4.3; Labesse 1991, Proposition 4).
-/

noncomputable section

namespace Langlands.RealReductive

open MeasureTheory
open scoped Manifold ContDiff _root_.Topology

attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Casimir multipliers tending to the identity** (Arthur 1983, Theorem III.4.1,
Theorem III.4.2 and Corollary III.4.3; Labesse 1991, Proposition 4). Let `G` be of inner type
(`R.IsInnerType`), so that the centre of the enveloping algebra acts by a character on every
irreducible Harish-Chandra module and clause (M1) applies to all of them. There are an invariant
form `B` of Cartan type and a basis `Y`, `s'` adapted to `B` with central Casimir element
`Ω = ∑ₐ s'ₐ Yₐ²` such that, for every Haar measure `μ` on `G`, there are linear maps `a ↦ a_α`,
for every Casimir multiplier `α` (profile `h`, radius `r`), from `R(𝔤, K)` and from the
bi-`K`-finite test functions to the bi-`K`-finite test functions, and a sequence `α_j` of
Casimir multipliers, such that
(M1) for every admissible Hilbert representation `π` whose Harish-Chandra module has
infinitesimal character `χ`, `π(a_α) v = H_h(χ(Ω)) π(a) v` and `π(φ_α) v = H_h(χ(Ω)) π(φ) v`
for `v ∈ V_K` (`π(φ)` is `∫ φ(g) π(g) dμ(g)`), as in `KFiniteMultiplierStatement`;
(L1) `∫_G a_{α_j} B' dμ → ∫_K h B' dk` for every `K`-finite density `h` on `K` (`a = h dk`)
and every smooth `B'` on `G`;
(L2) `∫_G φ_{α_j} B' dμ → ∫_G φ B' dμ` for every bi-`K`-finite test function `φ` and every
smooth `B'` on `G`.

The multipliers `α_j` approximate the Dirac measure at `0` of the Lie algebra of a Cartan
subgroup; their transforms tend to `1`, and the Paley–Wiener theorem gives the convergence
of `a_{α_j}` to `a`. The sources give this for every form of Cartan type; the statement asks
for one, which is all a use through the traces needs. -/
def KFiniteMultiplierLimitStatement (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)] : Prop :=
  R.IsInnerType →
  ∃ (B : R.CasimirForm) (N : ℕ) (Y : Module.Basis (Fin N) ℝ R.lieAlgebra) (s' : Fin N → ℝ),
    B.IsAdaptedBasis Y s' ∧ ∃ hΩ : R.casimir Y s' ∈ R.envelopingCenter,
  ∀ μ : Measure (⊤ : Subgroup G), μ.IsHaarMeasure →
  ∃ (M : CasimirMultiplier → R.kFiniteDistributionAlgebra →ₗ[ℂ] R.biKFiniteTestFunctions)
    (M' : CasimirMultiplier → R.biKFiniteTestFunctions →ₗ[ℂ] R.biKFiniteTestFunctions)
    (α : ℕ → CasimirMultiplier),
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
    -- (L1)
    (∀ h : G → ℂ, R.IsKFiniteDensity h →
      ∀ a : R.kFiniteDistributionAlgebra,
        (a : Module.End ℂ R.smoothTestFunctions) = R.densityOperator h →
      ∀ B' : G → ℂ,
        (letI := moduleNormedRing 𝔸
         letI := moduleNormedAlgebra 𝔸
         letI := R.expChartedSpace
         ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ B') →
        Filter.Tendsto
          (fun j => ∫ g : (⊤ : Subgroup G), (M (α j) a : G → ℂ) g * B' g ∂μ)
          Filter.atTop (𝓝 (∫ k, h k * B' k ∂R.maximalCompactHaar))) ∧
    -- (L2)
    ∀ φ : R.biKFiniteTestFunctions,
      ∀ B' : G → ℂ,
        (letI := moduleNormedRing 𝔸
         letI := moduleNormedAlgebra 𝔸
         letI := R.expChartedSpace
         ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ B') →
        Filter.Tendsto
          (fun j => ∫ g : (⊤ : Subgroup G), (M' (α j) φ : G → ℂ) g * B' g ∂μ)
          Filter.atTop (𝓝 (∫ g : (⊤ : Subgroup G), (φ : G → ℂ) g * B' g ∂μ))

end Langlands.RealReductive
