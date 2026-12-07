import Langlands.Analysis.SeveralComplex.EntireIdentity
import Langlands.Analysis.SeveralComplex.HolomorphicHyperplaneDivision
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Entire cancellation of hyperplane factors at a point

An entire scalar denominator that is a product of entire functions of affine
forms can be split into the hyperplane factors through a point and a factor
that is nonzero there. A cleared identity with an auxiliary multiplier
nonzero at the point suffices to divide an entire numerator by all these
hyperplane factors.
-/

noncomputable section

namespace Langlands.Analysis.SeveralComplex

open Set Filter
open scoped Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The product of the forms of hyperplanes through `s`, allowing repetitions. -/
def hyperplaneProduct (L : List (X →L[ℂ] ℂ)) (s x : X) : ℂ :=
  (L.map (fun ℓ => ℓ x - ℓ s)).prod

theorem differentiable_hyperplaneProduct (L : List (X →L[ℂ] ℂ)) (s : X) :
    Differentiable ℂ (hyperplaneProduct L s) := by
  induction L with
  | nil => exact differentiable_const _
  | cons ℓ L ih =>
    exact (ℓ.differentiable.sub_const (ℓ s)).mul ih

private theorem affineForm_ne_zero (s : X) {ℓ : X →L[ℂ] ℂ} (hℓ : ℓ ≠ 0) :
    (fun x => ℓ x - ℓ s) ≠ 0 := by
  intro h
  apply hℓ
  ext x
  have hs : ℓ s = 0 := by simpa using congrFun h (0 : X)
  simpa [hs] using congrFun h x

theorem hyperplaneProduct_ne_zero (L : List (X →L[ℂ] ℂ)) (s : X)
    (hL : ∀ ℓ ∈ L, ℓ ≠ 0) : hyperplaneProduct L s ≠ 0 := by
  induction L with
  | nil => exact fun h => one_ne_zero (congrFun h s)
  | cons ℓ L ih =>
    have hℓ := affineForm_ne_zero s (hL ℓ (by simp))
    have hrest := ih (fun a ha => hL a (List.mem_cons_of_mem _ ha))
    intro h
    apply hrest
    apply eq_zero_of_mul_eq_zero (ℓ.differentiable.sub_const (ℓ s)) hℓ
      (differentiable_hyperplaneProduct L s).continuous
    exact fun x => congrFun h x

/-- In a cleared identity with `d s ≠ 0`, hyperplane factors through `s`
on the right hand side divide the entire numerator on the left hand side. -/
theorem exists_entire_division_hyperplaneProduct [FiniteDimensional ℂ X]
    (L : List (X →L[ℂ] ℂ)) (s : X)
    (hL : ∀ ℓ ∈ L, ℓ ≠ 0) {d f g : X → ℂ}
    (hd : Differentiable ℂ d) (hds : d s ≠ 0)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ x, d x * f x = hyperplaneProduct L s x * g x) :
    ∃ q : X → ℂ, Differentiable ℂ q ∧ ∀ x, hyperplaneProduct L s x * q x = f x := by
  induction L generalizing f with
  | nil => exact ⟨f, hf, by simp [hyperplaneProduct]⟩
  | cons ℓ L ih =>
    have hℓ : ℓ ≠ 0 := hL ℓ (by simp)
    let T := ℓ.ker
    let e : T → X := fun v => s + (v : X)
    have he : Differentiable ℂ e := T.subtypeL.differentiable.const_add s
    have hed : (fun v => d (e v)) ≠ 0 := by
      intro hzero
      apply hds
      simpa [e] using congrFun hzero (0 : T)
    have heℓ (v : T) : ℓ (e v) = ℓ s := by
      have hv : ℓ v = 0 := v.property
      simp [e, hv]
    have hvanish : (fun v => f (e v)) = 0 := by
      apply eq_zero_of_mul_eq_zero (hd.comp he) hed (hf.comp he).continuous
      intro v
      change d (e v) * f (e v) = 0
      rw [h, hyperplaneProduct, List.map_cons, List.prod_cons, heℓ v]
      simp
    have hzero (x : X) (_ : x ∈ univ) (hx : ℓ x = ℓ s) : f x = 0 := by
      let v : T := ⟨x - s, by change ℓ (x - s) = 0; simp [hx]⟩
      have hv : e v = x := by simp [e, v]
      have hv0 : f (e v) = 0 := congrFun hvanish v
      rwa [hv] at hv0
    obtain ⟨u, hu⟩ : ∃ u, ℓ u ≠ 0 := by
      by_contra! h
      exact hℓ (ContinuousLinearMap.ext h)
    let v := (ℓ u)⁻¹ • u
    have hv : ℓ v = 1 := by simp [v, hu, smul_eq_mul]
    let p := affineHyperplaneQuotient ℓ (ℓ s) v f
    have hp : Differentiable ℂ p :=
      differentiableOn_univ.mp
        (differentiableOn_affineHyperplaneQuotient isOpen_univ hv hf.differentiableOn hzero)
    have hpeq (x : X) : (ℓ x - ℓ s) * p x = f x :=
      smul_affineHyperplaneQuotient hzero v (mem_univ x)
    have hcleared : ∀ x, d x * p x = hyperplaneProduct L s x * g x := by
      have hz : (fun x => d x * p x - hyperplaneProduct L s x * g x) = 0 := by
        apply eq_zero_of_mul_eq_zero (ℓ.differentiable.sub_const (ℓ s))
          (affineForm_ne_zero s hℓ)
          (((hd.mul hp).sub ((differentiable_hyperplaneProduct L s).mul hg)).continuous)
        intro x
        change (ℓ x - ℓ s) * (d x * p x - hyperplaneProduct L s x * g x) = 0
        rw [mul_sub, ← mul_left_comm (d x), hpeq, h]
        simp only [hyperplaneProduct, List.map_cons, List.prod_cons, mul_assoc, sub_self]
      exact fun x => sub_eq_zero.mp (congrFun hz x)
    obtain ⟨q, hq, hqeq⟩ := ih (fun a ha => hL a (List.mem_cons_of_mem _ ha)) hp hcleared
    refine ⟨q, hq, fun x => ?_⟩
    change ((ℓ x - ℓ s) * hyperplaneProduct L s x) * q x = f x
    rw [mul_assoc, hqeq x, hpeq x]

/-- An entire one-variable function has an entire factor obtained by
removing its full order of vanishing at a selected point. -/
theorem exists_entire_pow_factor {d : ℂ → ℂ} (hd : Differentiable ℂ d) (hd0 : d ≠ 0)
    (a : ℂ) :
    ∃ (n : ℕ) (u : ℂ → ℂ), Differentiable ℂ u ∧ u a ≠ 0 ∧
      ∀ z, d z = (z - a) ^ n * u z := by
  classical
  obtain ⟨n, v, hv, hva, heq⟩ :=
    ((hd.analyticAt a).exists_eventuallyEq_pow_smul_nonzero_iff).mpr
      (fun h => hd0 (eq_zero_of_eventuallyEq_zero hd h))
  let u (z : ℂ) := if z = a then v a else d z / (z - a) ^ n
  have huv : u =ᶠ[𝓝 a] v := by
    filter_upwards [heq] with z hz
    by_cases hza : z = a
    · simp [u, hza]
    · simp only [u, ite_eq_right hza]
      rw [div_eq_iff (pow_ne_zero _ (sub_ne_zero.mpr hza))]
      simpa [smul_eq_mul, mul_comm] using hz
  have hud : Differentiable ℂ u := by
    intro z
    by_cases hza : z = a
    · subst z
      exact hv.differentiableAt.congr_of_eventuallyEq huv
    · have hne : ∀ᶠ w in 𝓝 z, w ≠ a :=
        (isOpen_ne_fun continuous_id continuous_const).mem_nhds hza
      apply ((hd z).div (((differentiableAt_id.sub_const a).pow n))
        (pow_ne_zero _ (sub_ne_zero.mpr hza))).congr_of_eventuallyEq
      filter_upwards [hne] with w hw
      simp [u, hw]
  refine ⟨n, u, hud, by simpa [u] using hva, fun z => ?_⟩
  by_cases hza : z = a
  · subst z
    have h := (show d =ᶠ[𝓝 a] (fun z => (z - a) ^ n • v z) from heq).eq_of_nhds
    simpa [u, smul_eq_mul] using h
  · simp only [u, ite_eq_right hza]
    rw [mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hza))]

/-- Take out all factors through `s` from a nonzero product of entire
functions of affine forms. The remaining entire factor is nonzero at `s`. -/
theorem exists_hyperplaneProduct_factor_of_finset_prod {ι : Type*}
    (I : Finset ι) (ℓ : ι → X →L[ℂ] ℂ) (a : ι → ℂ) (d : ι → ℂ → ℂ)
    (hd : ∀ i ∈ I, Differentiable ℂ (d i))
    (h0 : ∃ t, ∏ i ∈ I, d i (ℓ i t + a i) ≠ 0) (s : X) :
    ∃ (L : List (X →L[ℂ] ℂ)) (q : X → ℂ),
      (∀ m ∈ L, m ≠ 0) ∧ Differentiable ℂ q ∧ q s ≠ 0 ∧
      ∀ t, (∏ i ∈ I, d i (ℓ i t + a i)) = hyperplaneProduct L s t * q t := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨[], 1, by simp, differentiable_const _, one_ne_zero, by simp [hyperplaneProduct]⟩
  | insert i I hi ih =>
    obtain ⟨t, ht⟩ := h0
    rw [Finset.prod_insert hi] at ht
    obtain ⟨L, q, hL, hqd, hqs, hq⟩ :=
      ih (fun j hj => hd j (Finset.mem_insert_of_mem hj)) ⟨t, (mul_ne_zero_iff.mp ht).2⟩
    have hdi : Differentiable ℂ (d i) := hd i (Finset.mem_insert_self i I)
    have hdi0 : d i (ℓ i t + a i) ≠ 0 := (mul_ne_zero_iff.mp ht).1
    by_cases hℓi : ℓ i = 0
    · have hda : d i (a i) ≠ 0 := by simpa [hℓi] using hdi0
      refine ⟨L, fun x => d i (a i) * q x, hL, hqd.const_mul _, mul_ne_zero hda hqs, fun x => ?_⟩
      rw [Finset.prod_insert hi, hq x]
      simp only [hℓi, zero_apply, zero_add, mul_left_comm]
    · have hdine : d i ≠ 0 := fun h => hdi0 (congrFun h _)
      obtain ⟨k, u, hud, hus, hu⟩ := exists_entire_pow_factor hdi hdine (ℓ i s + a i)
      refine ⟨List.replicate k (ℓ i) ++ L, fun x => u (ℓ i x + a i) * q x,
        ?_, (hud.comp ((ℓ i).differentiable.add_const _)).mul hqd, mul_ne_zero hus hqs, fun x => ?_⟩
      · intro m hm
        rcases List.mem_append.mp hm with hm | hm
        · rw [List.eq_of_mem_replicate hm]
          exact hℓi
        · exact hL m hm
      · rw [Finset.prod_insert hi, hq x, hu (ℓ i x + a i), add_sub_add_right_eq_sub]
        simp only [hyperplaneProduct, List.map_append, List.prod_append, List.map_replicate,
          List.prod_replicate]
        ring

end Langlands.Analysis.SeveralComplex
