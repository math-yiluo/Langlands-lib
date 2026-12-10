import Langlands.Analysis.SeveralComplex.CartanCube.RectangleCauchy
import Langlands.Analysis.SeveralComplex.CartanCube.Holomorphy
import Langlands.Analysis.SeveralComplex.CartanCube.Cube

/-! # The additive Cousin problem for a real cut of a cube, with bounds

Let `Q` be a cube in `σ → ℂ`, cut in the coordinate `j` along `re z_j = t` into the left half
`X' = Q.cutLeft j t`, the right half `X'' = Q.cutRight j t` and the slice `S = Q.slice j t`.
`exists_cousin_split` shows, for a finite coordinate type `σ` and a complete complex normed space
`V`: if `f : (σ → ℂ) → V` is holomorphic on the box thickening `S.thick δ` and bounded there by
`M`, then for every `0 < η < δ` there are `f'` holomorphic on `X'.thick (δ - η)` and
`f''` holomorphic on `X''.thick (δ - η)` with `f = f' - f''` on `S.thick (δ - η)` and
`‖f'‖, ‖f''‖ ≤ (4δ + ℓ) M / η`, where `ℓ` is the height of the `j`-th rectangle of `Q`.

The proof is the classical one (Cartan, *Séminaire* 1951/52, exposé 19; for the bounded split,
Gunning–Rossi, *Analytic functions of several complex variables*, §VI.E, Lemma 6, p. 198):
write `f` by the Cauchy integral formula in the variable `z_j` over the boundary of the rectangle
`[t - δ₁, t + δ₁] × [lo_j.im - δ₁, hi_j.im + δ₁]`, `δ₁ = δ - η / 2`, and split the boundary
along the line `re = t`. The contour integral over either part is holomorphic in `z` on any open
parameter domain on which (a) replacing `z_j` by any point of that part of the contour stays in
`S.thick δ`, where `f` is holomorphic, and (b) `z_j` avoids that part of the contour. For the
right part both conditions hold on `X'.thick (δ - η)`: the coordinates other than `j` stay within
`δ - η < δ` of those of `Q`, every contour point lies within `δ₁ < δ` of the `j`-th rectangle of
the slice, and `z_j` stays at distance at least `η / 2` from the right part. Similarly for the
left part on `X''.thick (δ - η)`. -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Analysis.SeveralComplex.CartanCube

open Complex Set MeasureTheory intervalIntegral Metric
open scoped Interval Real

variable {σ : Type*} [Fintype σ] [DecidableEq σ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The Cauchy kernel integrand `ζ ↦ (ζ - z_j)⁻¹ • f (z with z_j replaced by ζ)`. -/
def cauchyIntegrand (f : (σ → ℂ) → V) (j : σ) (z : σ → ℂ) (ζ : ℂ) : V :=
  (ζ - z j)⁻¹ • f (Function.update z j ζ)

omit [Fintype σ] in
theorem differentiable_update_right (j : σ) (z : σ → ℂ) :
    Differentiable ℂ fun ζ : ℂ => Function.update z j ζ := by
  refine differentiable_pi.2 fun k => ?_
  by_cases hk : k = j
  · subst hk; simp only [Function.update_self]; exact differentiable_id
  · simp only [Function.update_of_ne hk]; exact differentiable_const _

omit [Fintype σ] in
theorem continuous_update_uncurry (j : σ) {γ : ℝ → ℂ} (hγ : Continuous γ) :
    Continuous fun p : (σ → ℂ) × ℝ => Function.update p.1 j (γ p.2) :=
  continuous_fst.update j (hγ.comp continuous_snd)

/-- An integral of the Cauchy kernel integrand along a path is holomorphic in the parameter `z`
as long as the inserted points stay in the domain of `f` and the path avoids `z_j`. -/
theorem differentiableOn_segmentIntegral {D W : Set (σ → ℂ)} (hW : IsOpen W)
    {f : (σ → ℂ) → V} (hf : DifferentiableOn ℂ f D) (j : σ) {γ : ℝ → ℂ} (hγ : Continuous γ)
    {a b : ℝ} (hab : a ≤ b) (hmem : ∀ z ∈ W, ∀ θ ∈ Icc a b, Function.update z j (γ θ) ∈ D)
    (hne : ∀ z ∈ W, ∀ θ ∈ Icc a b, γ θ ≠ z j) :
    DifferentiableOn ℂ (fun z => ∫ θ in a..b, cauchyIntegrand f j z (γ θ)) W := by
  refine differentiableOn_intervalIntegral_Icc hW hab ?_ ?_
  · have h1 : ContinuousOn (fun p : (σ → ℂ) × ℝ => (γ p.2 - p.1 j)⁻¹) (W ×ˢ Icc a b) :=
      ContinuousOn.inv₀ (by fun_prop) fun p hp => sub_ne_zero.2 (hne p.1 hp.1 p.2 hp.2)
    have h2 : ContinuousOn (fun p : (σ → ℂ) × ℝ => f (Function.update p.1 j (γ p.2)))
        (W ×ˢ Icc a b) :=
      hf.continuousOn.comp (continuous_update_uncurry j hγ).continuousOn
        fun p hp => hmem p.1 hp.1 p.2 hp.2
    exact h1.smul h2
  · intro θ hθ
    have h1 : DifferentiableOn ℂ (fun z : σ → ℂ => (γ θ - z j)⁻¹) W :=
      DifferentiableOn.inv (by fun_prop) fun z hz => sub_ne_zero.2 (hne z hz θ hθ)
    have h2 : DifferentiableOn ℂ (fun z : σ → ℂ => f (Function.update z j (γ θ))) W :=
      hf.comp (differentiable_update j (γ θ)).differentiableOn fun z hz => hmem z hz θ hθ
    exact h1.smul h2

/-- The part of the boundary of `[x₀, x₁] × [y₀, y₁]` to the right of the line `re = t`. -/
def rightPart (F : ℂ → V) (t x₁ y₀ y₁ : ℝ) : V :=
  (∫ x : ℝ in t..x₁, F (x + y₀ * I)) - (∫ x : ℝ in t..x₁, F (x + y₁ * I)) +
    I • ∫ y : ℝ in y₀..y₁, F (x₁ + y * I)

/-- The part of the boundary of `[x₀, x₁] × [y₀, y₁]` to the left of the line `re = t`. -/
def leftPart (F : ℂ → V) (x₀ t y₀ y₁ : ℝ) : V :=
  (∫ x : ℝ in x₀..t, F (x + y₀ * I)) - (∫ x : ℝ in x₀..t, F (x + y₁ * I)) -
    I • ∫ y : ℝ in y₀..y₁, F (x₀ + y * I)

omit [Fintype σ] [DecidableEq σ] in
theorem rectIntegral_eq_leftPart_add_rightPart {F : ℂ → V} {x₀ t x₁ y₀ y₁ : ℝ} (h0 : x₀ ≤ t)
    (h1 : t ≤ x₁) (hF : ContinuousOn F (rectBoundary ⟨x₀, y₀⟩ ⟨x₁, y₁⟩)) :
    rectIntegral F ⟨x₀, y₀⟩ ⟨x₁, y₁⟩ = leftPart F x₀ t y₀ y₁ + rightPart F t x₁ y₀ y₁ := by
  have hb : IntervalIntegrable (fun x : ℝ => F (x + y₀ * I)) volume x₀ x₁ :=
    intervalIntegrable_bottom hF
  have ht : IntervalIntegrable (fun x : ℝ => F (x + y₁ * I)) volume x₀ x₁ :=
    intervalIntegrable_top hF
  have hsub1 : [[x₀, t]] ⊆ [[x₀, x₁]] := uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le h0 h1)
  have hsub2 : [[t, x₁]] ⊆ [[x₀, x₁]] := uIcc_subset_uIcc (mem_uIcc_of_le h0 h1) right_mem_uIcc
  have e1 := integral_add_adjacent_intervals (hb.mono_set hsub1) (hb.mono_set hsub2)
  have e2 := integral_add_adjacent_intervals (ht.mono_set hsub1) (ht.mono_set hsub2)
  change (∫ x : ℝ in x₀..x₁, F (x + y₀ * I)) - (∫ x : ℝ in x₀..x₁, F (x + y₁ * I)) +
    I • (∫ y : ℝ in y₀..y₁, F (x₁ + y * I)) - I • (∫ y : ℝ in y₀..y₁, F (x₀ + y * I)) = _
  rw [← e1, ← e2]
  simp only [leftPart, rightPart]
  abel

theorem norm_inv_sub_le {ζ w : ℂ} {r : ℝ} (hr : 0 < r)
    (h : r ≤ |(ζ - w).re| ∨ r ≤ |(ζ - w).im|) : ‖(ζ - w)⁻¹‖ ≤ r⁻¹ := by
  have : r ≤ ‖ζ - w‖ := by
    rcases h with h | h
    · exact h.trans (abs_re_le_norm _)
    · exact h.trans (abs_im_le_norm _)
  rw [norm_inv]
  exact inv_anti₀ hr this

theorem norm_intervalIntegral_le_of_le {G : ℝ → V} {a b K : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, ‖G x‖ ≤ K) : ‖∫ x in a..b, G x‖ ≤ K * (b - a) := by
  have := norm_integral_le_of_norm_le_const (a := a) (b := b) (f := G)
    fun x hx => h x (by rw [uIoc_of_le hab] at hx; exact Ioc_subset_Icc_self hx)
  rwa [abs_of_nonneg (sub_nonneg.2 hab)] at this

/-- **Additive Cousin problem with bounds** for the real cut of a cube along `re z_j = t`. -/
theorem exists_cousin_split [CompleteSpace V] (Q : Cube σ) (j : σ) {t : ℝ}
    (ht : t ≤ (Q.hi j).re) (ht' : (Q.lo j).re ≤ t) {δ η M : ℝ} (hη : 0 < η) (hηδ : η < δ)
    {f : (σ → ℂ) → V} (hf : DifferentiableOn ℂ f ((Q.slice j t).thick δ))
    (hM : ∀ z ∈ (Q.slice j t).thick δ, ‖f z‖ ≤ M) :
    ∃ f' f'' : (σ → ℂ) → V,
      DifferentiableOn ℂ f' ((Q.cutLeft j t ht ht').thick (δ - η)) ∧
      DifferentiableOn ℂ f'' ((Q.cutRight j t ht ht').thick (δ - η)) ∧
      (∀ z ∈ (Q.slice j t).thick (δ - η), f z = f' z - f'' z) ∧
      (∀ z ∈ (Q.cutLeft j t ht ht').thick (δ - η),
        ‖f' z‖ ≤ (4 * δ + ((Q.hi j).im - (Q.lo j).im)) * M / η) ∧
      (∀ z ∈ (Q.cutRight j t ht ht').thick (δ - η),
        ‖f'' z‖ ≤ (4 * δ + ((Q.hi j).im - (Q.lo j).im)) * M / η) := by
  set δ₁ := δ - η / 2 with hδ₁
  set x₀ := t - δ₁
  set x₁ := t + δ₁
  set y₀ := (Q.lo j).im - δ₁
  set y₁ := (Q.hi j).im + δ₁
  set S := (Q.slice j t).thick δ
  have hδ : 0 < δ := hη.trans hηδ
  have hδ₁ : 0 < δ₁ := by rw [hδ₁]; linarith
  have hx : x₀ ≤ x₁ := by simp only [x₀, x₁]; linarith
  have hy : y₀ ≤ y₁ := by simp only [y₀, y₁]; linarith [Q.im_le j]
  -- the contour stays in `S`
  have hmemS : ∀ z ∈ Q.thick δ, ∀ ζ : ℂ, x₀ ≤ ζ.re → ζ.re ≤ x₁ → y₀ ≤ ζ.im → ζ.im ≤ y₁ →
      Function.update z j ζ ∈ S := by
    intro z hz ζ h1 h2 h3 h4
    simp only [x₀, x₁, y₀, y₁] at h1 h2 h3 h4
    refine (Cube.mem_thick_slice ht ht').2 ⟨fun k => ?_, ?_, ?_⟩
    · by_cases hk : k = j
      · subst hk; simp only [Function.update_self]
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · simp only [Function.update_of_ne hk]; exact hz k
    · simp only [Function.update_self]; linarith
    · simp only [Function.update_self]; linarith
  have hM0 : 0 ≤ M := by
    have hz0 : Function.update Q.lo j ⟨t, (Q.lo j).im⟩ ∈ S :=
      (Q.slice j t).toSet_subset_thick hδ (Q.slice j t).lo_mem
    exact (norm_nonneg _).trans (hM _ hz0)
  have hthick : ∀ z ∈ Q.thick (δ - η), z ∈ Q.thick δ := fun z hz => Q.thick_mono (by linarith) hz
  -- the two halves of the Cauchy integral
  set F : (σ → ℂ) → ℂ → V := fun z => cauchyIntegrand f j z
  set c : ℂ := (2 * π * I)⁻¹
  refine ⟨fun z => c • rightPart (F z) t x₁ y₀ y₁, fun z => -(c • leftPart (F z) x₀ t y₀ y₁),
    ?_, ?_, ?_, ?_, ?_⟩
  · -- holomorphy of the right half on `X'.thick (δ - η)`
    have hW := (Q.cutLeft j t ht ht').isOpen_thick (δ - η)
    have hzW : ∀ z ∈ (Q.cutLeft j t ht ht').thick (δ - η),
        z ∈ Q.thick δ ∧ (z j).re < t + (δ - η) ∧ (Q.lo j).im - (δ - η) < (z j).im ∧
          (z j).im < (Q.hi j).im + (δ - η) := by
      intro z hz
      obtain ⟨hz1, hz2⟩ := Cube.mem_thick_cutLeft.1 hz
      exact ⟨hthick z hz1, hz2, (hz1 j).2.2.1, (hz1 j).2.2.2⟩
    refine DifferentiableOn.const_smul (DifferentiableOn.add (DifferentiableOn.sub ?_ ?_)
      (DifferentiableOn.const_smul ?_ _)) _
    · refine differentiableOn_segmentIntegral hW hf j (γ := fun x : ℝ => (x : ℂ) + y₀ * I)
        (by fun_prop) (by linarith : t ≤ x₁) (fun z hz x hx => hmemS z (hzW z hz).1 _ ?_ ?_ ?_ ?_)
        (fun z hz x _ h => ?_)
      · simp; linarith [hx.1]
      · simp; exact hx.2
      · simp
      · simp [hy]
      · have := congrArg Complex.im h; simp [y₀] at this; linarith [(hzW z hz).2.2.1]
    · refine differentiableOn_segmentIntegral hW hf j (γ := fun x : ℝ => (x : ℂ) + y₁ * I)
        (by fun_prop) (by linarith : t ≤ x₁) (fun z hz x hx => hmemS z (hzW z hz).1 _ ?_ ?_ ?_ ?_)
        (fun z hz x _ h => ?_)
      · simp; linarith [hx.1]
      · simp; exact hx.2
      · simp [hy]
      · simp
      · have := congrArg Complex.im h; simp [y₁] at this; linarith [(hzW z hz).2.2.2]
    · refine differentiableOn_segmentIntegral hW hf j (γ := fun y : ℝ => (x₁ : ℂ) + y * I)
        (by fun_prop) hy (fun z hz y hy' => hmemS z (hzW z hz).1 _ ?_ ?_ ?_ ?_)
        (fun z hz y _ h => ?_)
      · simp [hx]
      · simp
      · simp; exact hy'.1
      · simp; exact hy'.2
      · have := congrArg Complex.re h; simp [x₁] at this; linarith [(hzW z hz).2.1]
  · -- holomorphy of the left half on `X''.thick (δ - η)`
    have hW := (Q.cutRight j t ht ht').isOpen_thick (δ - η)
    have hzW : ∀ z ∈ (Q.cutRight j t ht ht').thick (δ - η),
        z ∈ Q.thick δ ∧ t - (δ - η) < (z j).re ∧ (Q.lo j).im - (δ - η) < (z j).im ∧
          (z j).im < (Q.hi j).im + (δ - η) := by
      intro z hz
      obtain ⟨hz1, hz2⟩ := Cube.mem_thick_cutRight.1 hz
      exact ⟨hthick z hz1, hz2, (hz1 j).2.2.1, (hz1 j).2.2.2⟩
    refine DifferentiableOn.neg (DifferentiableOn.const_smul (DifferentiableOn.sub
      (DifferentiableOn.sub ?_ ?_) (DifferentiableOn.const_smul ?_ _)) _)
    · refine differentiableOn_segmentIntegral hW hf j (γ := fun x : ℝ => (x : ℂ) + y₀ * I)
        (by fun_prop) (by linarith : x₀ ≤ t) (fun z hz x hx => hmemS z (hzW z hz).1 _ ?_ ?_ ?_ ?_)
        (fun z hz x _ h => ?_)
      · simp; exact hx.1
      · simp; linarith [hx.2]
      · simp
      · simp [hy]
      · have := congrArg Complex.im h; simp [y₀] at this; linarith [(hzW z hz).2.2.1]
    · refine differentiableOn_segmentIntegral hW hf j (γ := fun x : ℝ => (x : ℂ) + y₁ * I)
        (by fun_prop) (by linarith : x₀ ≤ t) (fun z hz x hx => hmemS z (hzW z hz).1 _ ?_ ?_ ?_ ?_)
        (fun z hz x _ h => ?_)
      · simp; exact hx.1
      · simp; linarith [hx.2]
      · simp [hy]
      · simp
      · have := congrArg Complex.im h; simp [y₁] at this; linarith [(hzW z hz).2.2.2]
    · refine differentiableOn_segmentIntegral hW hf j (γ := fun y : ℝ => (x₀ : ℂ) + y * I)
        (by fun_prop) hy (fun z hz y hy' => hmemS z (hzW z hz).1 _ ?_ ?_ ?_ ?_)
        (fun z hz y _ h => ?_)
      · simp
      · simp [hx]
      · simp; exact hy'.1
      · simp; exact hy'.2
      · have := congrArg Complex.re h; simp [x₀] at this; linarith [(hzW z hz).2.1]
  · -- the Cauchy formula on the slice neighbourhood
    intro z hz
    obtain ⟨hzQ, hzt1, hzt2⟩ := (Cube.mem_thick_slice ht ht').1 hz
    have hzQδ := hthick z hzQ
    have h1 : x₀ < (z j).re := by simp only [x₀]; linarith
    have h2 : (z j).re < x₁ := by simp only [x₁]; linarith
    have h3 : y₀ < (z j).im := by simp only [y₀]; linarith [(hzQ j).2.2.1]
    have h4 : (z j).im < y₁ := by simp only [y₁]; linarith [(hzQ j).2.2.2]
    have hmaps : MapsTo (fun ζ : ℂ => Function.update z j ζ) ([[x₀, x₁]] ×ℂ [[y₀, y₁]]) S := by
      intro ζ hζ
      rw [mem_reProdIm, uIcc_of_le hx, uIcc_of_le hy] at hζ
      exact hmemS z hzQδ ζ hζ.1.1 hζ.1.2 hζ.2.1 hζ.2.2
    have hgc : ContinuousOn (fun ζ => f (Function.update z j ζ)) ([[x₀, x₁]] ×ℂ [[y₀, y₁]]) :=
      hf.continuousOn.comp (differentiable_update_right j z).continuous.continuousOn hmaps
    have hgd : DifferentiableOn ℂ (fun ζ => f (Function.update z j ζ))
        (Ioo x₀ x₁ ×ℂ Ioo y₀ y₁) :=
      hf.comp (differentiable_update_right j z).differentiableOn fun ζ hζ => hmaps (by
        rw [mem_reProdIm, uIcc_of_le hx, uIcc_of_le hy]
        exact ⟨Ioo_subset_Icc_self hζ.1, Ioo_subset_Icc_self hζ.2⟩)
    have hcauchy := rectIntegral_smul_inv_sub (z := ⟨x₀, y₀⟩) (w := ⟨x₁, y₁⟩) h1 h2 h3 h4 hgc hgd
    simp only [Function.update_eq_self] at hcauchy
    have hnot := not_mem_rectBoundary (z := ⟨x₀, y₀⟩) (w := ⟨x₁, y₁⟩) h1 h2 h3 h4
    have hFc : ContinuousOn (F z) (rectBoundary ⟨x₀, y₀⟩ ⟨x₁, y₁⟩) := by
      have hinv : ContinuousOn (fun ζ : ℂ => (ζ - z j)⁻¹) (rectBoundary ⟨x₀, y₀⟩ ⟨x₁, y₁⟩) :=
        ContinuousOn.inv₀ (by fun_prop) fun ζ hζ => sub_ne_zero.2 fun h => hnot (h ▸ hζ)
      exact hinv.smul (hgc.mono (rectBoundary_subset _ _))
    have hsplit := rectIntegral_eq_leftPart_add_rightPart (F := F z) (t := t)
      (by simp only [x₀]; linarith : x₀ ≤ t) (by simp only [x₁]; linarith : t ≤ x₁) hFc
    have hFeq : rectIntegral (F z) ⟨x₀, y₀⟩ ⟨x₁, y₁⟩ = (2 * π * I) • f z := hcauchy
    have hc0 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    calc f z = c • ((2 * π * I) • f z) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
      _ = c • (leftPart (F z) x₀ t y₀ y₁ + rightPart (F z) t x₁ y₀ y₁) := by rw [← hFeq, hsplit]
      _ = c • rightPart (F z) t x₁ y₀ y₁ - -(c • leftPart (F z) x₀ t y₀ y₁) := by
        rw [smul_add]; abel
  · -- the bound for the right half
    intro z hz
    obtain ⟨hz1, hz2⟩ := Cube.mem_thick_cutLeft.1 hz
    have hzδ := hthick z hz1
    have hlo := (hz1 j).2.2.1
    have hhi := (hz1 j).2.2.2
    have hK : ∀ ζ : ℂ, x₀ ≤ ζ.re → ζ.re ≤ x₁ → y₀ ≤ ζ.im → ζ.im ≤ y₁ →
        (η / 2 ≤ |(ζ - z j).re| ∨ η / 2 ≤ |(ζ - z j).im|) → ‖F z ζ‖ ≤ (η / 2)⁻¹ * M := by
      intro ζ h1 h2 h3 h4 h5
      simp only [F, cauchyIntegrand, norm_smul]
      exact mul_le_mul (norm_inv_sub_le (by positivity) h5)
        (hM _ (hmemS z hzδ ζ h1 h2 h3 h4)) (norm_nonneg _) (by positivity)
    have e1 : ‖∫ x : ℝ in t..x₁, F z (x + y₀ * I)‖ ≤ (η / 2)⁻¹ * M * (x₁ - t) :=
      norm_intervalIntegral_le_of_le (by linarith) fun x hx => hK _ (by simp; linarith [hx.1])
        (by simp; exact hx.2) (by simp) (by simp [hy]) (Or.inr (by
          simp only [sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one,
            zero_add, y₀]
          rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith))
    have e2 : ‖∫ x : ℝ in t..x₁, F z (x + y₁ * I)‖ ≤ (η / 2)⁻¹ * M * (x₁ - t) :=
      norm_intervalIntegral_le_of_le (by linarith) fun x hx => hK _ (by simp; linarith [hx.1])
        (by simp; exact hx.2) (by simp [hy]) (by simp) (Or.inr (by
          simp only [sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one,
            zero_add, y₁]
          rw [abs_of_pos (by linarith)]; linarith))
    have e3 : ‖∫ y : ℝ in y₀..y₁, F z (x₁ + y * I)‖ ≤ (η / 2)⁻¹ * M * (y₁ - y₀) :=
      norm_intervalIntegral_le_of_le hy fun y hy' => hK _ (by simp [hx]) (by simp)
        (by simp; exact hy'.1) (by simp; exact hy'.2) (Or.inl (by
          simp only [sub_re, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero,
            zero_mul, sub_zero, add_zero, x₁]
          rw [abs_of_pos (by linarith)]; linarith))
    have hcn : ‖c‖ = (2 * π)⁻¹ := by
      simp [c, abs_of_pos Real.pi_pos]
    have hsum : ‖rightPart (F z) t x₁ y₀ y₁‖ ≤ (η / 2)⁻¹ * M * ((x₁ - t) + (x₁ - t) + (y₁ - y₀)) := by
      simp only [rightPart]
      calc _ ≤ ‖∫ x : ℝ in t..x₁, F z (x + y₀ * I)‖ + ‖∫ x : ℝ in t..x₁, F z (x + y₁ * I)‖ +
            ‖I • ∫ y : ℝ in y₀..y₁, F z (x₁ + y * I)‖ :=
              (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
        _ ≤ _ := by rw [norm_smul, norm_I, one_mul]; nlinarith
    rw [norm_smul, hcn]
    calc (2 * π)⁻¹ * ‖rightPart (F z) t x₁ y₀ y₁‖
        ≤ (2 * π)⁻¹ * ((η / 2)⁻¹ * M * ((x₁ - t) + (x₁ - t) + (y₁ - y₀))) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = π⁻¹ * ((4 * δ₁ + ((Q.hi j).im - (Q.lo j).im)) * M / η) := by
          simp only [x₁, y₀, y₁]; field_simp; ring
      _ ≤ 1 * ((4 * δ + ((Q.hi j).im - (Q.lo j).im)) * M / η) := by
          have hl := Q.im_le j
          refine mul_le_mul (inv_le_one_of_one_le₀ (by linarith [Real.one_le_pi_div_two])) ?_
            (div_nonneg (mul_nonneg (by linarith) hM0) hη.le) zero_le_one
          apply div_le_div_of_nonneg_right _ hη.le
          apply mul_le_mul_of_nonneg_right _ hM0
          linarith
      _ = _ := one_mul _
  · -- the bound for the left half
    intro z hz
    obtain ⟨hz1, hz2⟩ := Cube.mem_thick_cutRight.1 hz
    have hzδ := hthick z hz1
    have hlo := (hz1 j).2.2.1
    have hhi := (hz1 j).2.2.2
    have hK : ∀ ζ : ℂ, x₀ ≤ ζ.re → ζ.re ≤ x₁ → y₀ ≤ ζ.im → ζ.im ≤ y₁ →
        (η / 2 ≤ |(ζ - z j).re| ∨ η / 2 ≤ |(ζ - z j).im|) → ‖F z ζ‖ ≤ (η / 2)⁻¹ * M := by
      intro ζ h1 h2 h3 h4 h5
      simp only [F, cauchyIntegrand, norm_smul]
      exact mul_le_mul (norm_inv_sub_le (by positivity) h5)
        (hM _ (hmemS z hzδ ζ h1 h2 h3 h4)) (norm_nonneg _) (by positivity)
    have e1 : ‖∫ x : ℝ in x₀..t, F z (x + y₀ * I)‖ ≤ (η / 2)⁻¹ * M * (t - x₀) :=
      norm_intervalIntegral_le_of_le (by linarith) fun x hx => hK _ (by simp; exact hx.1)
        (by simp; linarith [hx.2]) (by simp) (by simp [hy]) (Or.inr (by
          simp only [sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one,
            zero_add, y₀]
          rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith))
    have e2 : ‖∫ x : ℝ in x₀..t, F z (x + y₁ * I)‖ ≤ (η / 2)⁻¹ * M * (t - x₀) :=
      norm_intervalIntegral_le_of_le (by linarith) fun x hx => hK _ (by simp; exact hx.1)
        (by simp; linarith [hx.2]) (by simp [hy]) (by simp) (Or.inr (by
          simp only [sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one,
            zero_add, y₁]
          rw [abs_of_pos (by linarith)]; linarith))
    have e3 : ‖∫ y : ℝ in y₀..y₁, F z (x₀ + y * I)‖ ≤ (η / 2)⁻¹ * M * (y₁ - y₀) :=
      norm_intervalIntegral_le_of_le hy fun y hy' => hK _ (by simp) (by simp [hx])
        (by simp; exact hy'.1) (by simp; exact hy'.2) (Or.inl (by
          simp only [sub_re, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero,
            zero_mul, sub_zero, add_zero, x₀]
          rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith))
    have hcn : ‖c‖ = (2 * π)⁻¹ := by
      simp [c, abs_of_pos Real.pi_pos]
    have hsum : ‖leftPart (F z) x₀ t y₀ y₁‖ ≤ (η / 2)⁻¹ * M * ((t - x₀) + (t - x₀) + (y₁ - y₀)) := by
      simp only [leftPart]
      calc _ ≤ ‖∫ x : ℝ in x₀..t, F z (x + y₀ * I)‖ + ‖∫ x : ℝ in x₀..t, F z (x + y₁ * I)‖ +
            ‖I • ∫ y : ℝ in y₀..y₁, F z (x₀ + y * I)‖ :=
              (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
        _ ≤ _ := by rw [norm_smul, norm_I, one_mul]; nlinarith
    rw [norm_neg, norm_smul, hcn]
    calc (2 * π)⁻¹ * ‖leftPart (F z) x₀ t y₀ y₁‖
        ≤ (2 * π)⁻¹ * ((η / 2)⁻¹ * M * ((t - x₀) + (t - x₀) + (y₁ - y₀))) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = π⁻¹ * ((4 * δ₁ + ((Q.hi j).im - (Q.lo j).im)) * M / η) := by
          simp only [x₀, y₀, y₁]; field_simp; ring
      _ ≤ 1 * ((4 * δ + ((Q.hi j).im - (Q.lo j).im)) * M / η) := by
          have hl := Q.im_le j
          refine mul_le_mul (inv_le_one_of_one_le₀ (by linarith [Real.one_le_pi_div_two])) ?_
            (div_nonneg (mul_nonneg (by linarith) hM0) hη.le) zero_le_one
          apply div_le_div_of_nonneg_right _ hη.le
          apply mul_le_mul_of_nonneg_right _ hM0
          linarith
      _ = _ := one_mul _

end Langlands.Analysis.SeveralComplex.CartanCube
