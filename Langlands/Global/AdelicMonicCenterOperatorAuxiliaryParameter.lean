import Langlands.Global.AdelicEisensteinRegularizedPairingSpectralSeparation

/-! # Central separation with an auxiliary parameter fixed on the modulus lines -/

noncomputable section

open Set

set_option autoImplicit false

namespace Langlands.Global

/-- The monic separation lemma also allows the coefficient map to depend on a
continuous function of the first parameter that is constant on the test lines. -/
def MonicCenterOperatorAuxiliaryParameterStatement : Prop :=
  ∀ {E₁ E₂ E₀ A D : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [TopologicalSpace E₂] [TopologicalSpace E₀]
    [Ring A] [Ring D] [Algebra ℂ A] [Algebra ℂ D] [Module.Finite ℂ D]
    (Y : Set (E₁ × E₂)) (v : E₁),
    (∀ y ∈ Y, ∀ t : ℝ, (y.1 + t • v, y.2) ∈ Y) →
    ∀ (c : E₁ → E₀), Continuous c →
    (∀ y ∈ Y, ∀ t : ℝ, c (y.1 + t • v) = c y.1) →
    ∀ (κ₀ : ℂ) (κ : E₁ →L[ℝ] ℂ), κ v ≠ 0 →
    ∀ {n : ℕ} (z : Fin n → A) (f : E₀ × E₂ → A →ₐ[ℂ] D),
    (∀ i (L : D →ₗ[ℂ] ℂ), Continuous fun y => L (f y (z i))) →
    ∃ Z : Set (E₁ × E₂), IsClosed Z ∧ Y ⊆ closure (Y \ Z) ∧
      ∀ y ∉ Z, let s := κ₀ + κ y.1
        ∃ w : A, f (c y.1, y.2) ((s ^ n • (1 : A) + ∑ i : Fin n, s ^ i.val • z i) * w) = 1

theorem exists_closed_exception_of_monic_center_operator_with_auxiliary :
    MonicCenterOperatorAuxiliaryParameterStatement := by
  intro E₁ E₂ E₀ A D _ _ _ _ _ _ _ _ _ Y v hline c hc hconst κ₀ κ hκ n z f hf
  let graph : E₁ × E₂ → E₁ × (E₀ × E₂) := fun y => (y.1, c y.1, y.2)
  let forget : E₁ × (E₀ × E₂) → E₁ × E₂ := fun y => (y.1, y.2.2)
  have hg : Continuous graph := continuous_fst.prodMk ((hc.comp continuous_fst).prodMk continuous_snd)
  have hforget : Continuous forget := continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have hline' : ∀ y ∈ graph '' Y, ∀ t : ℝ, (y.1 + t • v, y.2) ∈ graph '' Y := by
    rintro _ ⟨y, hy, rfl⟩ t
    refine ⟨(y.1 + t • v, y.2), hline y hy t, ?_⟩
    change (y.1 + t • v, c (y.1 + t • v), y.2) = (y.1 + t • v, c y.1, y.2)
    rw [hconst y hy t]
  obtain ⟨Z, hZc, hZd, hZ⟩ := exists_closed_exception_of_monic_center_operator
    (graph '' Y) v hline' κ₀ κ hκ z f hf
  refine ⟨graph ⁻¹' Z, hZc.preimage hg, ?_, fun y hy => hZ (graph y) hy⟩
  intro y hy
  have hd : graph y ∈ closure (graph '' Y \ Z) := hZd (mem_image_of_mem graph hy)
  have hm : MapsTo forget (graph '' Y \ Z) (Y \ graph ⁻¹' Z) := by
    rintro _ ⟨⟨x, hx, rfl⟩, h⟩
    exact ⟨hx, h⟩
  exact map_mem_closure hforget hd hm

end Langlands.Global
