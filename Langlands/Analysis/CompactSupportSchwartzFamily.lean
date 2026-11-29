import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-! # Uniform Schwartz bounds for sections of a compactly supported smooth function

For a smooth compactly supported `f : X × V → W` the sections `f(x, ·)` are Schwartz functions
on `V`, and every Schwartz seminorm of them is bounded uniformly in `x`.

* `exists_bound_section_iteratedFDeriv`: `‖Λ‖^k ‖D^n_Λ f(x, Λ)‖ ≤ B` for all `x`, `Λ`.
* `sectionSchwartz`: the section `f(x, ·)` as a Schwartz function.
* `exists_seminorm_sectionSchwartz_le`: a uniform bound for a finite supremum of seminorms. -/

noncomputable section

open scoped ContDiff SchwartzMap

namespace Langlands.Analysis

variable {X V W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The derivatives of a section `Λ ↦ f(x, Λ)` are those of `f` composed with `inr`. -/
theorem iteratedFDeriv_section {f : X × V → W} (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : X) (Λ : V) :
    iteratedFDeriv ℝ n (fun Λ' => f (x, Λ')) Λ =
      (iteratedFDeriv ℝ n f ((0, Λ) + (x, 0))).compContinuousLinearMap
        fun _ => ContinuousLinearMap.inr ℝ X V := by
  have h1 : (fun Λ' => f (x, Λ')) =
      (fun p : X × V => f (p + (x, 0))) ∘ ContinuousLinearMap.inr ℝ X V := by
    funext Λ'
    simp
  have hg : ContDiff ℝ ∞ (fun p : X × V => f (p + (x, 0))) :=
    hf.comp (contDiff_id.add contDiff_const)
  rw [h1, ContinuousLinearMap.iteratedFDeriv_comp_right _ hg _ (mod_cast le_top)]
  congr 1
  rw [iteratedFDeriv_comp_add_right]
  rfl

theorem norm_iteratedFDeriv_section_le {f : X × V → W} (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : X)
    (Λ : V) :
    ‖iteratedFDeriv ℝ n (fun Λ' => f (x, Λ')) Λ‖ ≤ ‖iteratedFDeriv ℝ n f (x, Λ)‖ := by
  rw [iteratedFDeriv_section hf]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hinr : ‖ContinuousLinearMap.inr ℝ X V‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ X V
  have hprod : ∏ _i : Fin n, ‖ContinuousLinearMap.inr ℝ X V‖ ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) hinr
  have hpt : ((0 : X), Λ) + (x, 0) = (x, Λ) := by simp
  rw [hpt]
  exact (mul_le_of_le_one_right (norm_nonneg _) hprod)

/-- **Uniform decay of the sections.** For a smooth compactly supported `f : X × V → W` and all
`k`, `n` there is `B` with `‖Λ‖^k ‖D^n_Λ f(x, Λ)‖ ≤ B` for all `x` and `Λ`. -/
theorem exists_bound_section_iteratedFDeriv {f : X × V → W} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (k n : ℕ) :
    ∃ B : ℝ, ∀ x Λ, ‖Λ‖ ^ k * ‖iteratedFDeriv ℝ n (fun Λ' => f (x, Λ')) Λ‖ ≤ B := by
  set g : X × V → ℝ := fun p => ‖p.2‖ ^ k * ‖iteratedFDeriv ℝ n f p‖
  have hg₁ : Continuous g := by
    apply Continuous.mul (by fun_prop)
    exact (hf.of_le (mod_cast le_top)).continuous_iteratedFDeriv'.norm
  have hg₂ : HasCompactSupport g := (hc.iteratedFDeriv _).norm.mul_left
  obtain ⟨B, hB⟩ := hg₁.bounded_above_of_compact_support hg₂
  refine ⟨B, fun x Λ => ?_⟩
  calc ‖Λ‖ ^ k * ‖iteratedFDeriv ℝ n (fun Λ' => f (x, Λ')) Λ‖
      ≤ ‖Λ‖ ^ k * ‖iteratedFDeriv ℝ n f (x, Λ)‖ :=
        mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_section_le hf n x Λ) (by positivity)
    _ = g (x, Λ) := rfl
    _ ≤ ‖g (x, Λ)‖ := Real.le_norm_self _
    _ ≤ B := hB _

theorem contDiff_section {f : X × V → W} (hf : ContDiff ℝ ∞ f) (x : X) :
    ContDiff ℝ ∞ (fun Λ => f (x, Λ)) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

omit [NormedSpace ℝ X] [NormedSpace ℝ V] [NormedSpace ℝ W] in
theorem hasCompactSupport_section [ProperSpace V] {f : X × V → W} (hc : HasCompactSupport f)
    (x : X) : HasCompactSupport (fun Λ => f (x, Λ)) := by
  obtain ⟨K, hK, hKf⟩ : ∃ K : Set (X × V), IsCompact K ∧ ∀ p ∉ K, f p = 0 :=
    ⟨tsupport f, hc, fun p hp => image_eq_zero_of_notMem_tsupport hp⟩
  apply HasCompactSupport.intro (hK.image continuous_snd)
  intro Λ hΛ
  apply hKf
  intro hmem
  exact hΛ ⟨(x, Λ), hmem, rfl⟩

/-- The section `Λ ↦ f(x, Λ)` of a smooth compactly supported function, as a Schwartz
function. -/
def sectionSchwartz [ProperSpace V] {f : X × V → W} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (x : X) : 𝓢(V, W) :=
  (hasCompactSupport_section hc x).toSchwartzMap (contDiff_section hf x)

@[simp] theorem sectionSchwartz_apply [ProperSpace V] {f : X × V → W} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (x : X) (Λ : V) : sectionSchwartz hf hc x Λ = f (x, Λ) :=
  rfl

/-- **Uniform seminorm bounds.** For every finite set `s` of orders there is `B` bounding the
supremum over `s` of the Schwartz seminorms of every section `f(x, ·)`. -/
theorem exists_seminorm_sectionSchwartz_le [ProperSpace V] {f : X × V → W}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (s : Finset (ℕ × ℕ)) :
    ∃ B : ℝ, ∀ x, (s.sup (schwartzSeminormFamily ℝ V W)) (sectionSchwartz hf hc x) ≤ B := by
  classical
  choose B hB using fun p : ℕ × ℕ => exists_bound_section_iteratedFDeriv hf hc p.1 p.2
  refine ⟨∑ p ∈ s, max (B p) 0, fun x => ?_⟩
  have hnonneg : 0 ≤ ∑ p ∈ s, max (B p) 0 :=
    Finset.sum_nonneg fun _ _ => le_max_right _ _
  refine Seminorm.finset_sup_apply_le hnonneg fun p hp => ?_
  have hle : B p ≤ ∑ q ∈ s, max (B q) 0 :=
    (le_max_left _ _).trans
      (Finset.single_le_sum (f := fun q => max (B q) 0) (fun _ _ => le_max_right _ _) hp)
  refine SchwartzMap.seminorm_le_bound ℝ p.1 p.2 _ hnonneg fun Λ => ?_
  exact (hB p x Λ).trans hle

end Langlands.Analysis
