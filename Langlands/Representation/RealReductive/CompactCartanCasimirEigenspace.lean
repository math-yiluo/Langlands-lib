import Langlands.Representation.RealReductive.CompactCartanCasimirValue
import Langlands.Representation.RealReductive.CompactCartanTranslationSpectrum
import Langlands.Representation.RealReductive.GeneralizedCentralCharacterDecomposition

/-! # Casimir separation of a compact Cartan parameter -/

noncomputable section

set_option autoImplicit false

open LieModule

universe u v w

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G) {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
  {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} {V : Type w} [AddCommGroup V] [Module ℂ V]

/-- Every occurring generalized central character comes from the given compact
Cartan parameter shifted by a finite sum of positive roots. -/
def HasPositiveRootShiftSpectrum (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    (lam : 𝔱 →ₗ[ℝ] ℂ) (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) : Prop :=
  ∀ γ : R.envelopingCenter →ₐ[ℂ] ℂ, generalizedEigenspace d γ ≠ ⊥ →
    ∃ roots : List (𝔱 →ₗ[ℝ] ℂ), (∀ α ∈ roots, α ∈ Δ) ∧
      γ = R.compactCartanCentralCharacter h𝔱 hΔ (lam + roots.sum)

/-- The bundled compact Cartan character evaluates the trace Casimir at the
parameter's squared norm minus the squared norm of the positive half sum. -/
theorem compactCartanCentralCharacter_traceCasimir (h𝔱 : R.IsCompactCartan 𝔱)
    (hΔ : R.IsPositiveSystem 𝔱 Δ) {lam : 𝔱 →ₗ[ℝ] ℂ} (hlam : ∀ X, (lam X).re = 0) :
    R.compactCartanCentralCharacter h𝔱 hΔ lam R.traceCasimir =
      R.compactCartanCasimirValue Δ lam :=
  R.traceCasimir_value_of_compactCartanParameter h𝔱 hΔ hlam
    (R.isInfinitesimalCharacterOfParameter_compactCartanCentralCharacter h𝔱 hΔ lam)

/-- For an imaginary dominant parameter, the trace Casimir value distinguishes
its generalized central character space from all nonempty positive-root shifts. -/
theorem maxGenEigenspace_traceCasimir_eq_generalizedEigenspace
    (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    {lam : 𝔱 →ₗ[ℝ] ℂ} (hlam : ∀ X, (lam X).re = 0) (hdom : R.IsDominant 𝔱 Δ lam)
    (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hfin : ∀ v, FiniteDimensional ℂ (envelopingCenterOrbitSpan d v))
    (hspectrum : R.HasPositiveRootShiftSpectrum h𝔱 hΔ lam d) :
    (UniversalEnvelopingAlgebra.lift ℂ d
      (R.traceCasimir : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra)).maxGenEigenspace
      (R.compactCartanCasimirValue Δ lam) =
        generalizedEigenspace d (R.compactCartanCentralCharacter h𝔱 hΔ lam) := by
  rw [← R.compactCartanCentralCharacter_traceCasimir h𝔱 hΔ hlam]
  apply maxGenEigenspace_center_eq_generalizedEigenspace d hfin R.traceCasimir
  intro γ hγ heval
  obtain ⟨roots, hroots, rfl⟩ := hspectrum γ hγ
  change R.compactCartanCentralCharacter h𝔱 hΔ (lam + roots.sum) =
    R.compactCartanCentralCharacter h𝔱 hΔ lam
  suffices roots = [] by simp only [this, List.sum_nil, add_zero]
  by_contra hne
  have hlt := R.rootPairing_self_lt_add_sum_positive h𝔱 hΔ hdom roots hroots hne
  have hsum (X : 𝔱) : ((lam + roots.sum) X).re = 0 := by
    let evalRe : (𝔱 →ₗ[ℝ] ℂ) →ₗ[ℝ] ℝ := Complex.reLm ∘ₗ LinearMap.applyₗ X
    suffices evalRe roots.sum = 0 by simpa [evalRe, hlam]
    rw [map_list_sum]
    apply List.sum_eq_zero
    intro r hr
    obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hr
    exact (compactCartanRootNegation R 𝔱 h𝔱 α (hΔ.isRoot R 𝔱 (hroots α hα))).1 X
  change R.compactCartanCentralCharacter h𝔱 hΔ (lam + roots.sum) R.traceCasimir =
    R.compactCartanCentralCharacter h𝔱 hΔ lam R.traceCasimir at heval
  rw [R.compactCartanCentralCharacter_traceCasimir h𝔱 hΔ hsum,
    R.compactCartanCentralCharacter_traceCasimir h𝔱 hΔ hlam] at heval
  have heq := congrArg Complex.re heval
  simp only [compactCartanCasimirValue, Complex.ofReal_re, sub_left_inj] at heq
  exact hlt.ne heq.symm

end Langlands.RealReductive.RealReductiveGroup
