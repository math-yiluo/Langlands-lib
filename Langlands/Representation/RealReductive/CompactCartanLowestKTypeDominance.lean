import Langlands.Representation.RealReductive.CompactCartanCorootPeriod
import Langlands.Representation.RealReductive.CompactCartanRhoPairing

/-! # Dominance of the compact highest weight at a singular parameter -/

noncomputable section

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
  {lam : 𝔱 →ₗ[ℝ] ℂ}

local notation "W" => (𝔱 →ₗ[ℝ] ℂ)

/-- Dominant integral weights for the compact positive roots in the chosen chamber. -/
def IsCompactCartanDominantIntegralWeight (𝔱 : LieSubalgebra ℝ R.lieAlgebra)
    (Δ : Set (𝔱 →ₗ[ℝ] ℂ)) (ν : 𝔱 →ₗ[ℝ] ℂ) : Prop :=
  R.IsDominant 𝔱 (R.compactPositiveRoots Δ) ν ∧ R.IsAnalyticallyIntegral 𝔱 ν

/-- Dominance on the simple compact roots implies dominance on all compact positive roots. -/
theorem isDominant_compactPositiveRoots_of_simple (h𝔱 : R.IsCompactCartan 𝔱)
    (hΔ : R.IsPositiveSystem 𝔱 Δ) {ν : W}
    (hs : ∀ α, IsSimpleRoot (R.compactPositiveRoots Δ) α → 0 ≤ R.rootPairing 𝔱 ν α) :
    R.IsDominant 𝔱 (R.compactPositiveRoots Δ) ν := by
  classical
  let S := R.compactPositiveRootsFinset h𝔱 hΔ
  have hmem {α : W} : α ∈ S ↔ α ∈ R.compactPositiveRoots Δ := R.mem_compactPositiveRootsFinset h𝔱 hΔ
  obtain ⟨X₀, _, hΔeq⟩ := hΔ
  let p : W →ₗ[ℝ] ℝ := Complex.imLm ∘ₗ LinearMap.applyₗ X₀
  have hp (α : W) (hα : α ∈ R.compactPositiveRoots Δ) : 0 < p α := (hΔeq ▸ hα.1).2
  let height (α : W) := (S.filter fun β => p β < p α).card
  have hlt {α β : W} (hβ : β ∈ R.compactPositiveRoots Δ) (h : p β < p α) :
      height β < height α := by
    apply Finset.card_lt_card
    refine (Finset.ssubset_iff_of_subset fun γ hγ => ?_).2
      ⟨β, Finset.mem_filter.mpr ⟨hmem.mpr hβ, h⟩, fun hh => (Finset.mem_filter.mp hh).2.false⟩
    obtain ⟨hγ, hγlt⟩ := Finset.mem_filter.mp hγ
    exact Finset.mem_filter.mpr ⟨hγ, hγlt.trans h⟩
  intro α hα
  suffices hn : ∀ n : ℕ, ∀ β ∈ R.compactPositiveRoots Δ, height β = n → 0 ≤ R.rootPairing 𝔱 ν β
    from hn _ α hα rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro β hβ hheight
    by_cases hsimple : IsSimpleRoot (R.compactPositiveRoots Δ) β
    · exact hs β hsimple
    · obtain ⟨γ, hγ, δ, hδ, rfl⟩ :
          ∃ γ ∈ R.compactPositiveRoots Δ, ∃ δ ∈ R.compactPositiveRoots Δ, β = γ + δ := by
        by_contra! h
        exact hsimple ⟨hβ, h⟩
      have hγlt : height γ < n := hheight ▸ hlt hγ (by
        rw [map_add]
        exact lt_add_of_pos_right _ (hp δ hδ))
      have hδlt : height δ < n := hheight ▸ hlt hδ (by
        rw [map_add]
        exact lt_add_of_pos_left _ (hp γ hγ))
      rw [R.rootPairing_add h𝔱.2]
      exact add_nonneg (ih _ hγlt γ hγ rfl) (ih _ hδlt δ hδ rfl)

/-- Twice the compact positive half sum is the differential of a Cartan character. -/
theorem isAnalyticallyIntegral_two_compactRho (h𝔱 : R.IsCompactCartan 𝔱)
    (hΔ : R.IsPositiveSystem 𝔱 Δ) :
    R.IsAnalyticallyIntegral 𝔱 (2 • rho (R.compactPositiveRoots Δ)) := by
  rw [← R.sum_compactPositiveRootsFinset_eq_two_rho h𝔱 hΔ]
  exact (R.analyticallyIntegralForms 𝔱).sum_mem fun _ h =>
    R.isAnalyticallyIntegral_of_isRoot h𝔱 ((R.mem_compactPositiveRootsFinset h𝔱 hΔ).mp h).2.1

/-- The compact highest weight formula gives a dominant integral weight for a dominant,
analytically integral shifted parameter which is nondegenerate on the compact simple walls. -/
theorem isCompactCartanDominantIntegralWeight_lowestKTypeWeight (hI : R.IsInnerType)
    (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    (hdom : R.IsDominant 𝔱 Δ lam) (hint : R.IsAnalyticallyIntegral 𝔱 (lam - rho Δ))
    (hnd : R.IsNondegenerateParameter 𝔱 lam Δ) :
    R.IsCompactCartanDominantIntegralWeight 𝔱 Δ (R.compactCartanLowestKTypeWeight Δ lam) := by
  let ν := R.compactCartanLowestKTypeWeight Δ lam
  refine ⟨R.isDominant_compactPositiveRoots_of_simple h𝔱 hΔ ?_, ?_⟩
  · intro α hs
    obtain ⟨hαΔ, hαc⟩ := hs.1
    let c := R.compactCartanCorootEvaluation α
    have hnorm : 0 < 2 / R.rootPairing 𝔱 α α :=
      div_pos (by norm_num)
        (R.rootPairing_self_pos_of_isEllipticCartan hI h𝔱.isEllipticCartan hαc.1)
    have hlam : 0 ≤ c lam := by
      rw [R.compactCartanCorootEvaluation_apply]
      exact mul_nonneg hnorm.le (hdom α hαΔ)
    have hcompact := R.compactCartanCorootEvaluation_compactRho_of_isSimpleRoot hI h𝔱 hΔ hs
    have he : c ν = c lam + c (rho Δ) - 2 := by
      change c (rho (R.compactPositiveRoots Δ)) = 1 at hcompact
      change c (lam + rho Δ - 2 • rho (R.compactPositiveRoots Δ)) = _
      rw [map_sub, map_add, map_nsmul, hcompact]
      norm_num
    have hn : 0 ≤ c ν := by
      rw [he]
      by_cases hsfull : IsSimpleRoot Δ α
      · have hfull := R.compactCartanCorootEvaluation_rho_of_isSimpleRoot hI h𝔱 hΔ hαc hsfull
        have hlampos : 0 < c lam := by
          rw [R.compactCartanCorootEvaluation_apply]
          exact mul_pos hnorm (lt_of_le_of_ne (hdom α hαΔ) (hnd α hsfull hαc).symm)
        obtain ⟨m, hm⟩ :=
          R.exists_int_compactCartanCorootEvaluation_of_isAnalyticallyIntegral hI h𝔱 hαc.1 hint
        rw [map_sub, hfull] at hm
        have hm₁ : (-1 : ℤ) < m := by
          exact_mod_cast (show (-1 : ℝ) < (m : ℝ) by linarith)
        have hm₀ : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ m)
        change c (rho Δ) = 1 at hfull
        linarith
      · have hfull :=
          R.two_le_compactCartanCorootEvaluation_rho_of_not_isSimpleRoot hI h𝔱 hΔ hαc hαΔ hsfull
        change 2 ≤ c (rho Δ) at hfull
        linarith
    by_contra! hlt
    rw [R.compactCartanCorootEvaluation_apply] at hn
    exact hn.not_gt (mul_neg_of_pos_of_neg hnorm hlt)
  · change R.IsAnalyticallyIntegral 𝔱 ν
    have hsum : ν = lam - rho Δ + 2 • rho Δ - 2 • rho (R.compactPositiveRoots Δ) := by
      dsimp only [ν, compactCartanLowestKTypeWeight]
      abel
    rw [hsum]
    exact (R.analyticallyIntegralForms 𝔱).sub_mem
      ((R.analyticallyIntegralForms 𝔱).add_mem hint (R.isAnalyticallyIntegral_two_rho h𝔱 hΔ))
      (R.isAnalyticallyIntegral_two_compactRho h𝔱 hΔ)

end Langlands.RealReductive.RealReductiveGroup
