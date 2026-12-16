import Langlands.Endoscopy.Weighted.UnitPowerNormProof

/-! # Pullback of logarithmic germs on split tori -/

open Filter Topology Langlands.LocalField

namespace Langlands.Endoscopy.Weighted.LogGerm

universe u

/-- Extend the comparison on generators to their span, with equality near the base point. -/
private theorem pullback_span {X Y : Type*} {l : Filter X} {ξ : X → Y}
    {s : Set (Y → ℂ)} {t : Set (X → ℂ)}
    (h : ∀ f ∈ s, ∃ g ∈ t, f ∘ ξ =ᶠ[l] g) {v : Y → ℂ} (hv : v ∈ Submodule.span ℂ s) :
    ∃ w ∈ Submodule.span ℂ t, v ∘ ξ =ᶠ[l] w := by
  induction hv using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨g, hg, he⟩ := h f hf
    exact ⟨g, Submodule.subset_span hg, he⟩
  | zero => exact ⟨0, Submodule.zero_mem _, EventuallyEq.rfl⟩
  | add _ _ _ _ ih₁ ih₂ =>
    obtain ⟨f, hf, he⟩ := ih₁
    obtain ⟨g, hg, he'⟩ := ih₂
    exact ⟨f + g, Submodule.add_mem _ hf hg, he.add he'⟩
  | smul c _ _ ih =>
    obtain ⟨f, hf, he⟩ := ih
    refine ⟨c • f, Submodule.smul_mem _ c hf, ?_⟩
    filter_upwards [he] with a ha
    exact congrArg (c • ·) ha

/-- A unit power preserves the logarithmic factor and detects the root wall near one. -/
private theorem compare_roots {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {I J : Type} [Fintype I] [Fintype J]
    {S : Finset (I → ℤ)} {S' : Finset (J → ℤ)} {ξ : Torus F I →* Torus F J}
    {b : (J → ℤ) → I → ℤ} {m : (J → ℤ) → ℕ} (hr : RootPullback S S' ξ b m) :
    ∀ᶠ a in 𝓝 (1 : Torus F I), ∀ α ∈ S',
      residueNormalizedAbsoluteValue F ((eval α (ξ a) : F) - (eval α (ξ a) : F)⁻¹) =
        residueNormalizedAbsoluteValue F ((eval (b α) a : F) - (eval (b α) a : F)⁻¹) ∧
      (eval α (ξ a) = 1 → eval (b α) a = 1) := by
  apply (eventually_all_finite S'.finite_toSet).mpr
  intro α hα
  obtain ⟨_, hm, he⟩ := hr.1 α hα
  have hc : Continuous (eval (F := F) (b α)) := by
    unfold eval
    exact continuous_finsetProd _ fun i _ => (continuous_apply i).zpow (b α i)
  have ht : Tendsto (eval (F := F) (b α)) (𝓝 1) (𝓝 1) := by
    simpa [eval] using hc.tendsto 1
  filter_upwards [ht.eventually (unitPowerNorm F (m α) hm)] with a ha
  constructor
  · rw [he a, Units.val_pow_eq_pow_val]
    exact ha.1
  · intro hwall
    apply Units.ext
    apply (AbsoluteValue.map_sub_eq_zero_iff (residueNormalizedAbsoluteValue F) _ _).mp
    rw [Units.val_one, ← ha.2, ← Units.val_pow_eq_pow_val, ← he a, hwall, Units.val_one,
      sub_self, map_zero]

/-- Pullback preserves the permitted products, logarithmic germs and their given constants. -/
theorem logPullback : LogPullbackStatement.{u} := by
  intro F _ _ _ _ _ I J _ _ S S' ξ b m hc hr
  have hroots := compare_roots hr
  have hmono : ∀ n (α : Fin n → J → ℤ), Permitted S' α →
      monomial α ∘ ξ =ᶠ[𝓝 1] monomial (b ∘ α) := by
    intro n α hα
    filter_upwards [hroots] with a ha
    simp only [Function.comp_apply, monomial]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [(ha (α i) (hα.1 i)).1]
  have hprod : ∀ f ∈ products F S', ∃ g ∈ products F S, f ∘ ξ =ᶠ[𝓝 1] g := by
    rintro _ ⟨n, hn, α, hα, rfl⟩
    exact ⟨monomial (b ∘ α), ⟨n, hn, b ∘ α, hr.2 n α hα, rfl⟩, hmono n α hα⟩
  have hfull : ∀ f ∈ insert 1 (products F S'), ∃ g ∈ insert 1 (products F S),
      f ∘ ξ =ᶠ[𝓝 1] g := by
    rintro f (rfl | hf)
    · exact ⟨1, Set.mem_insert _ _, EventuallyEq.rfl⟩
    · obtain ⟨g, hg, he⟩ := hprod f hf
      exact ⟨g, Set.mem_insert_of_mem _ hg, he⟩
  have ht : Tendsto ξ (𝓝 1) (𝓝 1) := by simpa using hc.tendsto 1
  have hgen : ∀ {f g}, GenericEq S' f g → GenericEq S (f ∘ ξ) (g ∘ ξ) := by
    intro f g h
    filter_upwards [hroots, ht.eventually h] with a ha he hreg
    exact he fun α hα hwall => hreg (b α) (hr.1 α hα).1 ((ha α hα).2 hwall)
  refine ⟨hmono, ?_, ?_⟩
  · rintro f ⟨v, hv, he⟩
    obtain ⟨w, hw, hwv⟩ := pullback_span hfull hv
    refine ⟨w, hw, ?_⟩
    filter_upwards [hgen he, hwv] with a ha hb hreg
    exact (ha hreg).trans hb
  · rintro f c ⟨v, hv, he⟩
    obtain ⟨w, hw, hwv⟩ := pullback_span hprod hv
    refine ⟨w, hw, ?_⟩
    filter_upwards [hgen he, hwv] with a ha hb hreg
    exact (ha hreg).trans (congrArg (c + ·) hb)

end Langlands.Endoscopy.Weighted.LogGerm
