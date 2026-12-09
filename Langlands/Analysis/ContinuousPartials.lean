import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! # Differentiability from continuous partial derivatives -/

noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped ContDiff

namespace Langlands.Analysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Continuous partial derivatives give the derivative.** A function on `ℝᵈ` whose partial
derivatives `D j` exist everywhere and are continuous has derivative `h ↦ ∑ⱼ hⱼ • D j s`. -/
theorem hasFDerivAt_of_hasDerivAt_update {d : ℕ} {g : (Fin d → ℝ) → F}
    {D : Fin d → (Fin d → ℝ) → F}
    (hg : ∀ j s, HasDerivAt (fun t => g (Function.update s j t)) (D j s) (s j))
    (hD : ∀ j, Continuous (D j)) (s : Fin d → ℝ) :
    HasFDerivAt g
      (∑ j, (ContinuousLinearMap.proj j : (Fin d → ℝ) →L[ℝ] ℝ).smulRight (D j s)) s := by
  induction d with
  | zero =>
    have h : g = fun _ => g s := funext fun s' => congrArg g (Subsingleton.elim s' s)
    rw [h, Finset.univ_eq_empty, Finset.sum_empty]
    exact hasFDerivAt_const _ _
  | succ d ih =>
    have hcons : ∀ t : ℝ, Continuous fun s' : Fin d → ℝ => (Fin.cons t s' : Fin (d + 1) → ℝ) :=
      fun t => continuous_const.finCons continuous_id
    have hcons2 : Continuous fun p : ℝ × (Fin d → ℝ) => (Fin.cons p.1 p.2 : Fin (d + 1) → ℝ) :=
      Continuous.finCons (A := fun _ => ℝ) continuous_fst continuous_snd
    let f : ℝ → (Fin d → ℝ) → F := fun t s' => g (Fin.cons t s')
    let f₁ : ℝ → (Fin d → ℝ) → ℝ →L[ℝ] F := fun t s' =>
      (1 : ℝ →L[ℝ] ℝ).smulRight (D 0 (Fin.cons t s'))
    let f₂ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] F := fun t s' =>
      ∑ j : Fin d, (ContinuousLinearMap.proj j : (Fin d → ℝ) →L[ℝ] ℝ).smulRight
        (D j.succ (Fin.cons t s'))
    have df₁ : ∀ v : ℝ × (Fin d → ℝ), HasFDerivAt (f · v.2) (f₁ v.1 v.2) v.1 := by
      intro v
      have h := hg 0 (Fin.cons v.1 v.2)
      simp only [Fin.cons_zero, Fin.update_cons_zero] at h
      exact h.hasFDerivAt
    have df₂ : ∀ v : ℝ × (Fin d → ℝ), HasFDerivAt (f v.1 ·) (f₂ v.1 v.2) v.2 := by
      intro v
      refine ih (g := fun s' => g (Fin.cons v.1 s'))
        (D := fun j s' => D j.succ (Fin.cons v.1 s')) (fun j s' => ?_)
        (fun j => (hD j.succ).comp (hcons v.1)) v.2
      have h := hg j.succ (Fin.cons v.1 s')
      simp only [Fin.cons_succ] at h
      simpa only [Fin.cons_update] using h
    have cf₁ : Continuous (Function.uncurry f₁) :=
      (ContinuousLinearMap.smulRightL ℝ ℝ F (1 : ℝ →L[ℝ] ℝ)).continuous.comp
        ((hD 0).comp hcons2)
    have cf₂ : Continuous (Function.uncurry f₂) :=
      continuous_finsetSum _ fun j _ =>
        (ContinuousLinearMap.smulRightL ℝ (Fin d → ℝ) F
          (ContinuousLinearMap.proj j)).continuous.comp ((hD j.succ).comp hcons2)
    have hstrict := hasStrictFDerivAt_uncurry_coprod (u := (s 0, Fin.tail s)) (f := f) (f₁ := f₁) (f₂ := f₂)
      (Eventually.of_forall df₁) (Eventually.of_forall df₂) cf₁.continuousAt cf₂.continuousAt
    let T : (Fin (d + 1) → ℝ) →L[ℝ] ℝ × (Fin d → ℝ) :=
      (ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj j.succ)
    have hT : ∀ s', T s' = (s' 0, Fin.tail s') := fun s' => rfl
    have hgT : g = Function.uncurry f ∘ T := by
      funext s'
      simp only [Function.comp_apply, hT, Function.uncurry_apply_pair, f, Fin.cons_self_tail]
    have hcomp := hstrict.hasFDerivAt.comp s (T.hasFDerivAt (x := s))
    rw [hgT]
    refine hcomp.congr_fderiv ?_
    ext1 h
    show f₁ (s 0) (Fin.tail s) (h 0) + f₂ (s 0) (Fin.tail s) (Fin.tail h) = _
    simp [f₁, f₂, Fin.sum_univ_succ, Fin.cons_self_tail, Fin.tail]

/-- **Smoothness of a family closed under partial derivatives.** If continuous functions `g i`
on `ℝᵈ` have partial derivatives `∂ⱼ (g i) = ∑ₐ c j a • g (σ i a)`, a finite sum with smooth
coefficients `c j a`, then every `g i` is smooth. -/
theorem contDiff_of_hasDerivAt_update {ι A : Type*} [Fintype A] {d : ℕ}
    {g : ι → (Fin d → ℝ) → F} {c : Fin d → A → (Fin d → ℝ) → ℝ} {σ : ι → A → ι}
    (hc : ∀ j a, ContDiff ℝ ∞ (c j a)) (hg0 : ∀ i, Continuous (g i))
    (hg : ∀ i j s, HasDerivAt (fun t => g i (Function.update s j t))
      (∑ a, c j a s • g (σ i a) s) (s j)) (i : ι) :
    ContDiff ℝ ∞ (g i) := by
  have hn : ∀ n : ℕ, ∀ i, ContDiff ℝ n (g i) := by
    intro n
    induction n with
    | zero => exact fun i => contDiff_zero.2 (hg0 i)
    | succ n ih =>
      intro i
      rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
      have hD : ∀ j, ContDiff ℝ n fun s => ∑ a, c j a s • g (σ i a) s := fun j =>
        ContDiff.sum fun a _ => ((hc j a).of_le (by exact_mod_cast le_top)).smul (ih (σ i a))
      refine ⟨fun s => ∑ j, (ContinuousLinearMap.proj j : (Fin d → ℝ) →L[ℝ] ℝ).smulRight
        (∑ a, c j a s • g (σ i a) s), ?_, fun s => ?_⟩
      · exact ContDiff.sum fun j _ => contDiff_const.smulRight (hD j)
      · refine hasFDerivAt_of_hasDerivAt_update (hg i) (fun j => ?_) s
        exact continuous_finsetSum _ fun a _ => (hc j a).continuous.smul (hg0 (σ i a))
  exact contDiff_infty.2 fun n => hn n i

end Langlands.Analysis
