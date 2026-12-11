import Langlands.Representation.RealReductive.KFiniteMultiplierLimitStatement

/-!
# Comparison of the two multiplier statements

`KFiniteMultiplierStatement` and `KFiniteMultiplierLimitStatement` share a common part: one
form of Cartan type with an adapted basis and central Casimir element, and for every Haar
measure maps `a ↦ a_α`, `φ ↦ φ_α` with clause (M1) and a sequence of multipliers with the limit
(L1), the unnormalized form of clause (M4). This module names that common part
`KFiniteMultiplierCasimirLimit` and proves that each statement gives it: the limit statement
for groups of inner type, and the multiplier statement as soon as some form of Cartan type has an
adapted basis with central Casimir element.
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

/-- **The common part of the two multiplier statements.** There are a form `B` of Cartan type
and a basis `Y`, `s'` adapted to `B` with central Casimir element `Ω`, such that for every Haar
measure `μ` on `G` there are linear maps `a ↦ a_α` (on `R(𝔤, K)`) and `φ ↦ φ_α` (on the
bi-`K`-finite test functions), for every Casimir multiplier `α`, and a sequence `α_j` with
(M1) `π(a_α) v = H_h(χ(Ω)) π(a) v` and `π(φ_α) v = H_h(χ(Ω)) π(φ) v` on the Harish-Chandra
module of every admissible Hilbert representation with infinitesimal character `χ`, and
(L1) `∫_G a_{α_j} B' dμ → ∫_K h B' dk` for every `K`-finite density `h` on `K` (`a = h dk`) and
every smooth `B'`. -/
def KFiniteMultiplierCasimirLimit (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)] : Prop :=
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
          Filter.atTop (𝓝 (∫ k, h k * B' k ∂R.maximalCompactHaar)))

/-- **The limit statement gives the common part.** For `G` of inner type,
`KFiniteMultiplierLimitStatement` gives (M1) and the unnormalized (M4) by forgetting (L2). -/
theorem kFiniteMultiplierCasimirLimit_of_limit (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)]
    (h : KFiniteMultiplierLimitStatement.{u, v, w} R) (hI : R.IsInnerType) :
    KFiniteMultiplierCasimirLimit.{u, v, w} R := by
  obtain ⟨B, N, Y, s', hB, hΩ, hμ⟩ := h hI
  refine ⟨B, N, Y, s', hB, hΩ, fun μ hμ' => ?_⟩
  obtain ⟨M, M', α, h1, hL1, -⟩ := hμ μ hμ'
  exact ⟨M, M', α, h1, hL1⟩

/-- **The multiplier statement gives the common part.** If some form of Cartan type has an
adapted basis with central Casimir element, `KFiniteMultiplierStatement`, applied with the
identity automorphism and any `w₀` in (M4), gives (M1) and the limit (L1). -/
theorem kFiniteMultiplierCasimirLimit_of_multiplier (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)]
    (h : KFiniteMultiplierStatement.{u, v, w} R)
    (hB : ∃ (B : R.CasimirForm) (N : ℕ) (Y : Module.Basis (Fin N) ℝ R.lieAlgebra)
      (s' : Fin N → ℝ), B.IsAdaptedBasis Y s' ∧ R.casimir Y s' ∈ R.envelopingCenter) :
    KFiniteMultiplierCasimirLimit.{u, v, w} R := by
  obtain ⟨B, N, Y, s', hB, hΩ⟩ := hB
  refine ⟨B, N, Y, s', hB, hΩ, fun μ hμ => ?_⟩
  obtain ⟨M, M', h1, -, -, -, -, -, -, hM4⟩ :=
    h (RealReductiveGroup.SmoothKAutomorphism.refl (R := R)) (Or.inl rfl) LinearMap.id
      (fun _ => rfl) B (fun _ _ => rfl) Y s' hB hΩ μ hμ
  obtain ⟨α, -, -, hL1⟩ := hM4 0
  exact ⟨M, M', α, h1, hL1⟩

end Langlands.RealReductive
