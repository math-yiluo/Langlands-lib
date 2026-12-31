import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Max

/-! # Counting by successive images in eigenspaces -/

noncomputable section
set_option autoImplicit false
open Submodule Module

namespace Langlands.Analysis

variable {E B I : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup B] [Module ℂ B]

/-- A polynomial bound for the dimension spanned by each finite family in a
spectral window. No topology on the ambient vector space is required. -/
def HasPolynomialRowSpan (P : ℝ → E → Prop) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ R : ℝ, 1 ≤ R → ∀ (J : Type) [Fintype J]
    (s : J → ℝ) (e : J → E), (∀ i, ‖(s i : ℂ)‖ ≤ R) → (∀ i, P (s i) (e i)) →
    (finrank ℂ (span ℂ (Set.range e)) : ℝ) ≤ C * R ^ k

namespace HasPolynomialRowSpan

variable {P Q : ℝ → E → Prop} {T : ℝ → B → Prop}

theorem mono (h : HasPolynomialRowSpan P) (hle : ∀ s x, Q s x → P s x) :
    HasPolynomialRowSpan Q := by
  obtain ⟨C, hC, k, hd⟩ := h
  exact ⟨C, hC, k, fun R hr J _ s e hs he => hd R hr J s e hs (fun i => hle _ _ (he i))⟩

/-- Lift a basis of the image and subtract the lifted expansion. Each correction
stays at the original spectral value, even if the relation is multivalued. -/
theorem eliminate [Fintype I] (L : ℝ → Submodule ℂ (E × B)) (A : B →ₗ[ℂ] B)
    (s : I → ℝ) (e : I → E) (b : I → B) (h : ∀ i, (e i, b i) ∈ L (s i))
    (ha : ∀ i, A (b i) = (s i : ℂ) • b i) :
    ∃ v : I → E, (∀ i, (v i, 0) ∈ L (s i)) ∧
      finrank ℂ (span ℂ (Set.range e)) ≤ finrank ℂ (span ℂ (Set.range v)) +
        finrank ℂ (span ℂ (Set.range b)) := by
  classical
  obtain ⟨J, u, hu, hsp, hli⟩ := exists_linearIndependent' ℂ b
  let : Fintype J := Fintype.ofInjective u hu
  have hrep (i : I) : b i ∈ span ℂ (Set.range (b ∘ u)) := by
    rw [hsp]
    exact subset_span (Set.mem_range_self _)
  choose c hc using fun i => (mem_span_range_iff_exists_fun ℂ).mp (hrep i)
  have hs (i : I) (j : J) (hj : c i j ≠ 0) : s (u j) = s i := by
    have he : ∑ j, (c i j * (s (u j) : ℂ)) • (b ∘ u) j =
        ∑ j, ((s i : ℂ) * c i j) • (b ∘ u) j := by
      simp only [mul_smul, Function.comp_apply, ← ha, ← map_smul, ← map_sum, ← Finset.smul_sum]
      change A (∑ j, c i j • (b ∘ u) j) = (s i : ℂ) • ∑ j, c i j • (b ∘ u) j
      rw [hc, ha]
    have hy := Fintype.linearIndependent_iffₛ.mp hli _ _ he j
    rw [mul_comm (s i : ℂ)] at hy
    exact Complex.ofReal_injective (mul_left_cancel₀ hj hy)
  let t (i : I) := ∑ j, c i j • e (u j)
  let v (i : I) := e i - t i
  refine ⟨v, fun i => ?_, ?_⟩
  · have hsum : ∑ j, c i j • (e (u j), b (u j)) ∈ L (s i) := by
      refine Submodule.sum_mem _ fun j _ => ?_
      by_cases hj : c i j = 0
      · rw [hj, zero_smul]; exact zero_mem _
      exact Submodule.smul_mem _ _ ((hs i j hj) ▸ h (u j))
    have hp : ∑ j, c i j • (e (u j), b (u j)) = (t i, b i) := by
      apply Prod.ext
      · simp [Prod.fst_sum, t]
      · rw [Prod.snd_sum]
        exact hc i
    rw [hp] at hsum
    simpa [v, Prod.mk_sub_mk] using (L (s i)).sub_mem (h i) hsum
  · let V := span ℂ (Set.range v)
    let W := span ℂ (Set.range (e ∘ u))
    have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite _ (Set.finite_range _)
    have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite _ (Set.finite_range _)
    have hle : span ℂ (Set.range e) ≤ V ⊔ W := by
      refine span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      refine mem_sup.mpr ⟨v i, subset_span (Set.mem_range_self _), t i, ?_, sub_add_cancel _ _⟩
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (subset_span ⟨j, rfl⟩)
    rw [← hsp, finrank_span_eq_card hli]
    exact (Submodule.finrank_mono hle).trans ((finrank_add_le_finrank_add_finrank V W).trans
      (Nat.add_le_add_left (finrank_range_le_card (R := ℂ) (e ∘ u)) _))

/-- The zero-image sector and the space of allowed images can be counted
separately. The exponent in the resulting bound is their maximum. -/
theorem of_image (hQ : HasPolynomialRowSpan Q) (hT : HasPolynomialRowSpan T)
    (L : ℝ → Submodule ℂ (E × B)) (A : B →ₗ[ℂ] B)
    (hker : ∀ s x, (x, 0) ∈ L s → Q s x)
    (him : ∀ s x, P s x → ∃ y, (x, y) ∈ L s ∧ A y = (s : ℂ) • y ∧ T s y) :
    HasPolynomialRowSpan P := by
  obtain ⟨C, hC, m, hm⟩ := hQ
  obtain ⟨D, hD, n, hn⟩ := hT
  refine ⟨C + D, add_nonneg hC hD, max m n, ?_⟩
  intro R hR J _ s e hs he
  choose b hb ha ht using fun i => him _ _ (he i)
  obtain ⟨v, hv, hr⟩ := eliminate L A s e b hb ha
  rw [add_mul]
  have hle := Nat.cast_le (α := ℝ) |>.mpr hr
  rw [Nat.cast_add] at hle
  refine hle.trans (add_le_add ((hm R hR J s v hs (fun i => hker _ _ (hv i))).trans ?_)
    ((hn R hR J s b hs ht).trans ?_))
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (le_max_left _ _)) hC
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (le_max_right _ _)) hD

/-- Remove a finite family of constraints in order of decreasing degree. In
applying the step for a face, all strictly lower faces are still constrained. -/
theorem of_flag {ι : Type*} [DecidableEq ι] (D : Finset ι) (d : ι → ℕ)
    (F : Finset ι → ℝ → E → Prop) (h : HasPolynomialRowSpan (F D))
    (step : ∀ (S : Finset ι) (i : ι), S ⊆ D → i ∈ D → i ∉ S →
      (∀ j ∈ D, d j < d i → j ∈ S) →
      HasPolynomialRowSpan (F (insert i S)) → HasPolynomialRowSpan (F S)) :
    HasPolynomialRowSpan (F ∅) := by
  suffices ∀ W : Finset ι, W ⊆ D → HasPolynomialRowSpan (F (D \ W)) by
    simpa using this D (Finset.Subset.refl _)
  intro W
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    intro hW
    rcases W.eq_empty_or_nonempty with rfl | hw
    · simpa using h
    obtain ⟨i, hi, hm⟩ := W.exists_min_image d hw
    refine step (D \ W) i Finset.sdiff_subset (hW hi)
      (fun hj => (Finset.mem_sdiff.mp hj).2 hi) (fun j hj hlt =>
        Finset.mem_sdiff.mpr ⟨hj, fun hjw => hlt.not_ge (hm j hjw)⟩) ?_
    have he : insert i (D \ W) = D \ (W.erase i) := by
      ext j
      by_cases hj : j = i
      · subst j; simp [hW hi]
      simp [hj]
    rw [he]
    exact ih (W.erase i) (Finset.erase_ssubset hi) ((Finset.erase_subset i W).trans hW)

end HasPolynomialRowSpan
end Langlands.Analysis
