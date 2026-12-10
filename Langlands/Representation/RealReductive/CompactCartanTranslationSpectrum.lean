import Langlands.Representation.RealReductive.EllipticCartanZeroGroup
import Langlands.Representation.RealReductive.Levi
import Mathlib.Algebra.Order.BigOperators.Group.List

/-! # Norm growth under positive-root shifts of a compact Cartan parameter -/

noncomputable section

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G) {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

/-- The root pairing as a real-linear functional of its first argument. -/
def rootPairingLeft (α : 𝔱 →ₗ[ℝ] ℂ) : (𝔱 →ₗ[ℝ] ℂ) →ₗ[ℝ] ℝ :=
  Complex.imLm ∘ₗ LinearMap.applyₗ (R.corootVector 𝔱 α)

/-- Evaluating the left functional recovers the root pairing with its fixed second argument. -/
theorem rootPairingLeft_apply (α lam : 𝔱 →ₗ[ℝ] ℂ) :
    R.rootPairingLeft α lam = R.rootPairing 𝔱 lam α :=
  rfl

/-- The pairing on forms on a subalgebra of `𝔨` is symmetric. -/
theorem rootPairing_comm (h𝔱 : 𝔱 ≤ R.realKAlgebra) (α β : 𝔱 →ₗ[ℝ] ℂ) :
    R.rootPairing 𝔱 α β = R.rootPairing 𝔱 β α := by
  have hα := R.isCorootVector_corootVector 𝔱 (R.exists_isCorootVector h𝔱 α)
  have hβ := R.isCorootVector_corootVector 𝔱 (R.exists_isCorootVector h𝔱 β)
  unfold rootPairing
  rw [← hα (R.corootVector 𝔱 β), ← hβ (R.corootVector 𝔱 α), traceForm_comm]

/-- A form on a subalgebra of `𝔨` with nonzero imaginary part has positive self-pairing. -/
theorem rootPairing_self_pos_of_im_ne_zero (h𝔱 : 𝔱 ≤ R.realKAlgebra)
    {α : 𝔱 →ₗ[ℝ] ℂ} {X : 𝔱} (hX : (α X).im ≠ 0) : 0 < R.rootPairing 𝔱 α α := by
  let H := R.corootVector 𝔱 α
  have hc : R.IsCorootVector 𝔱 α H :=
    R.isCorootVector_corootVector 𝔱 (R.exists_isCorootVector h𝔱 α)
  have hH : (H : R.lieAlgebra) ≠ 0 := by
    intro h0
    apply hX
    rw [← hc X, h0, ZeroMemClass.coe_zero, traceForm_zero_left, neg_zero]
  change 0 < (α H).im
  rw [← hc H]
  exact R.neg_traceForm_self_pos (h𝔱 H.property) hH

/-- Adding a nonempty sum of positive roots strictly increases the squared norm of a dominant
compact Cartan parameter. -/
theorem rootPairing_self_lt_add_sum_positive (h𝔱 : R.IsCompactCartan 𝔱)
    {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (hΔ : R.IsPositiveSystem 𝔱 Δ)
    {lam : 𝔱 →ₗ[ℝ] ℂ} (hdom : R.IsDominant 𝔱 Δ lam)
    (roots : List (𝔱 →ₗ[ℝ] ℂ)) (hmem : ∀ α ∈ roots, α ∈ Δ) (hne : roots ≠ []) :
    R.rootPairing 𝔱 lam lam < R.rootPairing 𝔱 (lam + roots.sum) (lam + roots.sum) := by
  have hcross : 0 ≤ R.rootPairing 𝔱 lam roots.sum := by
    rw [R.rootPairing_comm h𝔱.2 lam roots.sum]
    rw [← R.rootPairingLeft_apply, map_list_sum]
    apply List.sum_nonneg
    intro x hx
    obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hx
    rw [R.rootPairingLeft_apply, R.rootPairing_comm h𝔱.2 α lam]
    exact hdom α (hmem α hα)
  obtain ⟨X₀, -, rfl⟩ := hΔ
  let evalIm : (𝔱 →ₗ[ℝ] ℂ) →ₗ[ℝ] ℝ := Complex.imLm ∘ₗ LinearMap.applyₗ X₀
  have hchamber : 0 < (roots.sum X₀).im := by
    change 0 < evalIm roots.sum
    rw [map_list_sum]
    refine List.sum_pos _ ?_ (by simpa using hne)
    intro x hx
    obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hx
    exact (hmem α hα).2
  have hself := R.rootPairing_self_pos_of_im_ne_zero h𝔱.2 hchamber.ne'
  have hadd (α β γ : 𝔱 →ₗ[ℝ] ℂ) :
      R.rootPairing 𝔱 (α + β) γ = R.rootPairing 𝔱 α γ + R.rootPairing 𝔱 β γ := by
    exact (R.rootPairingLeft γ).map_add α β
  rw [R.rootPairing_add h𝔱.2, hadd, hadd, R.rootPairing_comm h𝔱.2 roots.sum lam]
  linarith

end Langlands.RealReductive.RealReductiveGroup
