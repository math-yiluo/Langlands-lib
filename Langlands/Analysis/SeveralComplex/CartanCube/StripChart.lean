import Langlands.Analysis.SeveralComplex.CartanCube.HolChart
import Langlands.Analysis.SeveralComplex.CartanCube.Cube
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! # Strip coordinates on a product with a polydisc

The map `z ↦ (e^z - 1)/(e^z + 1) = tanh (z/2)` is a biholomorphism from the strip
`|Im z| < π/2` onto the unit disc, with inverse `u ↦ log ((1 + u)/(1 - u))`. Applied in the
coordinates `ι` of `ℂ^κ × ℂ^ι` it identifies `ℂ^κ × strip^ι` with the product `ℂ^κ × Δ` of `ℂ^κ`
with a polydisc (`stripMap`, `stripInv`). For finite `κ` and finite `ι` (either may be empty)
the strip product has an explicit exhaustion by closed cubes, each in the interior of the next
(`stripCube`); when `ι` is empty both products are the whole space. Precomposing a holomorphic chart with such a biholomorphism
gives a new holomorphic chart (`HolChart.precomp`). -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Analysis.SeveralComplex.CartanCube

open TopologicalSpace Set Filter _root_.Topology
open Langlands.Cohomology.ArtinComparison

/-! ### Precomposition of a chart with a biholomorphism -/

namespace HolChart

variable {P : _root_.CategoryTheory.Over (_root_.AlgebraicGeometry.Spec (.of ℂ))} {σ : Type}
  [Fintype σ] (c : HolChart P σ)

/-- The chart `c` precomposed with a biholomorphism `g` from `Y'` onto an open subset `V` of the
chart domain, with inverse `h`. -/
def precomp (Y' V : Opens (σ → ℂ)) (hV : V ≤ c.Y) (g h : (σ → ℂ) → (σ → ℂ))
    (hg : MapsTo g Y' V) (hh : MapsTo h V Y') (hgh : ∀ x ∈ V, g (h x) = x)
    (hhg : ∀ x ∈ Y', h (g x) = x) (hga : ∀ x ∈ Y', AnalyticAt ℂ g x)
    (hha : ∀ x ∈ V, AnalyticAt ℂ h x) : HolChart P σ where
  Y := Y'
  range := c.Φ V
  toFun := c.toFun ∘ g
  invFun := h ∘ c.invFun
  toFun_mem x hx := c.toFun_mem_Φ (hg hx) (hV (hg hx))
  invFun_mem y hy := hh hy.2
  left_inv x hx := by
    simp only [Function.comp_apply]
    rw [c.left_inv _ (hV (hg hx)), hhg x hx]
  right_inv y hy := by
    simp only [Function.comp_apply]
    rw [hgh _ hy.2, c.right_inv y hy.1]
  continuousOn_toFun := by
    refine ContinuousOn.comp (t := c.Y) c.continuousOn_toFun ?_ fun x hx => hV (hg hx)
    exact fun x hx => (hga x hx).continuousAt.continuousWithinAt
  continuousOn_invFun := by
    refine ContinuousOn.comp (t := V) ?_ (c.continuousOn_invFun.mono (c.Φ_le_range V))
      fun y hy => hy.2
    exact fun x hx => (hha x hx).continuousAt.continuousWithinAt
  isComplexAnalyticAt_comp y hy f hf := by
    exact c.isComplexAnalyticAt_comp y hy.1 (f ∘ h)
      (AnalyticAt.comp (g := f) (f := h) (x := c.invFun y) hf (hha _ hy.2))
  analyticAt_comp x hx g' hg' := by
    have := c.analyticAt_comp (g x) (hV (hg hx)) g' hg'
    exact this.comp (hga x hx)

lemma precomp_Y (Y' V : Opens (σ → ℂ)) (hV : V ≤ c.Y) (g h : (σ → ℂ) → (σ → ℂ)) (hg hh hgh hhg
    hga hha) : (c.precomp Y' V hV g h hg hh hgh hhg hga hha).Y = Y' := rfl

lemma precomp_range (Y' V : Opens (σ → ℂ)) (hV : V ≤ c.Y) (g h : (σ → ℂ) → (σ → ℂ)) (hg hh hgh
    hhg hga hha) : (c.precomp Y' V hV g h hg hh hgh hhg hga hha).range = c.Φ V := rfl

/-- The image of the whole chart domain is the range of the chart. -/
lemma Φ_Y : c.Φ c.Y = c.range :=
  le_antisymm (c.Φ_le_range _) fun y hy => ⟨hy, c.invFun_mem y hy⟩

end HolChart

/-! ### The strip and the disc -/

open Complex in
/-- The biholomorphism `z ↦ (e^z - 1)/(e^z + 1)` from the strip `|Im z| < π/2` onto the unit disc. -/
def thHalf (z : ℂ) : ℂ := (exp z - 1) / (exp z + 1)

open Complex in
/-- The inverse `u ↦ log ((1 + u)/(1 - u))` of `thHalf`. -/
def thHalfInv (u : ℂ) : ℂ := log ((1 + u) / (1 - u))

lemma re_exp_pos {z : ℂ} (hz : |z.im| < Real.pi / 2) : 0 < (Complex.exp z).re := by
  rw [Complex.exp_re]
  have h := abs_lt.1 hz
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨h.1, h.2⟩)

lemma exp_add_one_ne_zero {z : ℂ} (hz : |z.im| < Real.pi / 2) : Complex.exp z + 1 ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at h'
  linarith [re_exp_pos hz]

lemma norm_thHalf_lt_one {z : ℂ} (hz : |z.im| < Real.pi / 2) : ‖thHalf z‖ < 1 := by
  have hw := re_exp_pos hz
  have hne := exp_add_one_ne_zero hz
  rw [thHalf, norm_div, div_lt_one (norm_pos_iff.2 hne),
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.sub_im, Complex.add_im,
    Complex.one_im, sub_zero, add_zero]
  nlinarith

lemma one_sub_ne_zero_of_norm_lt_one {u : ℂ} (hu : ‖u‖ < 1) : 1 - u ≠ 0 := by
  intro h
  have : u = 1 := (sub_eq_zero.1 h).symm
  rw [this, norm_one] at hu
  exact lt_irrefl _ hu

lemma re_pos_of_norm_lt_one {u : ℂ} (hu : ‖u‖ < 1) : 0 < ((1 + u) / (1 - u)).re := by
  have hn : 0 < Complex.normSq (1 - u) :=
    Complex.normSq_pos.2 (one_sub_ne_zero_of_norm_lt_one hu)
  have hu2 : u.re * u.re + u.im * u.im < 1 := by
    have h := pow_lt_one₀ (norm_nonneg u) hu two_ne_zero
    rwa [Complex.sq_norm, Complex.normSq_apply] at h
  rw [Complex.div_re, ← add_div]
  apply div_pos _ hn
  simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
    Complex.sub_im, zero_add, zero_sub]
  nlinarith

lemma thHalf_thHalfInv {u : ℂ} (hu : ‖u‖ < 1) : thHalf (thHalfInv u) = u := by
  have h1 := one_sub_ne_zero_of_norm_lt_one hu
  have hw0 : (1 + u) / (1 - u) ≠ 0 := fun h => by
    have := re_pos_of_norm_lt_one hu
    rw [h, Complex.zero_re] at this
    exact lt_irrefl _ this
  rw [thHalf, thHalfInv, Complex.exp_log hw0, div_sub_one h1, div_add_one h1,
    div_div_div_cancel_right₀ h1]
  rw [show 1 + u - (1 - u) = 2 * u by ring, show 1 + u + (1 - u) = 2 by ring]
  field_simp

lemma thHalfInv_thHalf {z : ℂ} (hz : |z.im| < Real.pi / 2) : thHalfInv (thHalf z) = z := by
  have hne := exp_add_one_ne_zero hz
  have h : (1 + thHalf z) / (1 - thHalf z) = Complex.exp z := by
    rw [thHalf, one_add_div hne, one_sub_div hne, div_div_div_cancel_right₀ hne]
    rw [show Complex.exp z + 1 + (Complex.exp z - 1) = 2 * Complex.exp z by ring,
      show Complex.exp z + 1 - (Complex.exp z - 1) = 2 by ring]
    field_simp
  have h' := abs_lt.1 hz
  rw [thHalfInv, h, Complex.log_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

lemma abs_im_thHalfInv_lt {u : ℂ} (hu : ‖u‖ < 1) : |(thHalfInv u).im| < Real.pi / 2 := by
  rw [thHalfInv, Complex.log_im]
  exact Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (re_pos_of_norm_lt_one hu))

lemma analyticAt_thHalf {z : ℂ} (hz : |z.im| < Real.pi / 2) : AnalyticAt ℂ thHalf z :=
  (analyticAt_cexp.sub analyticAt_const).div (analyticAt_cexp.add analyticAt_const)
    (exp_add_one_ne_zero hz)

lemma analyticAt_thHalfInv {u : ℂ} (hu : ‖u‖ < 1) : AnalyticAt ℂ thHalfInv u :=
  ((analyticAt_const.add analyticAt_id).div (analyticAt_const.sub analyticAt_id)
    (one_sub_ne_zero_of_norm_lt_one hu)).clog
    (Complex.mem_slitPlane_iff.2 (Or.inl (re_pos_of_norm_lt_one hu)))

/-! ### Strip coordinates on `ℂ^κ × ℂ^ι` -/

variable {κ ι : Type} (c₀ : ι → ℂ) (r : ℝ)

/-- The product `ℂ^κ × strip^ι` of `ℂ^κ` with the strips `|Im z| < π/2`. -/
def stripSet [Fintype ι] : Opens (κ ⊕ ι → ℂ) :=
  ⟨{ξ | ∀ j, |(ξ (Sum.inr j)).im| < Real.pi / 2}, by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt
      (continuous_abs.comp (Complex.continuous_im.comp (continuous_apply _))) continuous_const⟩

/-- The product `ℂ^κ × Δ` of `ℂ^κ` with the polydisc of centre `c₀` and radius `r`. -/
def polySet [Fintype ι] : Opens (κ ⊕ ι → ℂ) :=
  ⟨{x | ∀ j, ‖x (Sum.inr j) - c₀ j‖ < r}, by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt
      (continuous_norm.comp ((continuous_apply _).sub continuous_const)) continuous_const⟩

lemma mem_stripSet [Fintype ι] {ξ : κ ⊕ ι → ℂ} :
    ξ ∈ stripSet (κ := κ) (ι := ι) ↔ ∀ j, |(ξ (Sum.inr j)).im| < Real.pi / 2 := Iff.rfl

lemma mem_polySet [Fintype ι] {x : κ ⊕ ι → ℂ} : x ∈ polySet c₀ r ↔ ∀ j, ‖x (Sum.inr j) - c₀ j‖ < r := Iff.rfl

/-- The strip coordinates `ℂ^κ × strip^ι → ℂ^κ × Δ`. -/
def stripMap (ξ : κ ⊕ ι → ℂ) : κ ⊕ ι → ℂ
  | Sum.inl k => ξ (Sum.inl k)
  | Sum.inr j => c₀ j + r * thHalf (ξ (Sum.inr j))

/-- The inverse of the strip coordinates. -/
def stripInv (x : κ ⊕ ι → ℂ) : κ ⊕ ι → ℂ
  | Sum.inl k => x (Sum.inl k)
  | Sum.inr j => thHalfInv ((x (Sum.inr j) - c₀ j) / r)

variable {r}

lemma norm_div_lt_one {x c : ℂ} (hr : 0 < r) (h : ‖x - c‖ < r) : ‖(x - c) / r‖ < 1 := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
  exact (div_lt_one hr).2 h

lemma mapsTo_stripMap [Fintype ι] (hr : 0 < r) :
    MapsTo (stripMap (κ := κ) c₀ r) (stripSet (κ := κ) (ι := ι) : Set (κ ⊕ ι → ℂ))
      (polySet (κ := κ) c₀ r : Set (κ ⊕ ι → ℂ)) := fun ξ hξ j => by
  change ‖c₀ j + r * thHalf (ξ (Sum.inr j)) - c₀ j‖ < r
  rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  exact mul_lt_of_lt_one_right hr (norm_thHalf_lt_one (hξ j))

lemma mapsTo_stripInv [Fintype ι] (hr : 0 < r) :
    MapsTo (stripInv (κ := κ) c₀ r) (polySet (κ := κ) c₀ r : Set (κ ⊕ ι → ℂ))
      (stripSet (κ := κ) (ι := ι) : Set (κ ⊕ ι → ℂ)) := fun _ hx j =>
  abs_im_thHalfInv_lt (norm_div_lt_one hr (hx j))

lemma stripMap_stripInv [Fintype ι] (hr : 0 < r) {x : κ ⊕ ι → ℂ} (hx : x ∈ polySet c₀ r) :
    stripMap c₀ r (stripInv c₀ r x) = x := by
  funext i
  rcases i with k | j
  · rfl
  · change c₀ j + r * thHalf (thHalfInv ((x (Sum.inr j) - c₀ j) / r)) = x (Sum.inr j)
    rw [thHalf_thHalfInv (norm_div_lt_one hr (hx j))]
    have : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    field_simp
    ring

lemma stripInv_stripMap [Fintype ι] (hr : 0 < r) {ξ : κ ⊕ ι → ℂ}
    (hξ : ξ ∈ stripSet (κ := κ) (ι := ι)) :
    stripInv c₀ r (stripMap c₀ r ξ) = ξ := by
  funext i
  rcases i with k | j
  · rfl
  · change thHalfInv ((c₀ j + r * thHalf (ξ (Sum.inr j)) - c₀ j) / r) = ξ (Sum.inr j)
    have : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ this, thHalfInv_thHalf (hξ j)]

lemma analyticAt_apply_pi {σ : Type} [Fintype σ] (i : σ) (x : σ → ℂ) :
    AnalyticAt ℂ (fun ξ : σ → ℂ => ξ i) x :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ => ℂ) i).analyticAt x

lemma analyticAt_stripMap [Fintype κ] [Fintype ι] {ξ : κ ⊕ ι → ℂ}
    (hξ : ξ ∈ stripSet (κ := κ) (ι := ι)) :
    AnalyticAt ℂ (stripMap c₀ r) ξ := by
  rw [analyticAt_pi_iff]
  rintro (k | j)
  · exact analyticAt_apply_pi _ ξ
  · show AnalyticAt ℂ (fun x : κ ⊕ ι → ℂ => c₀ j + (r : ℂ) * thHalf (x (Sum.inr j))) ξ
    have h1 : AnalyticAt ℂ (fun x : κ ⊕ ι → ℂ => thHalf (x (Sum.inr j))) ξ :=
      AnalyticAt.comp (g := thHalf) (f := fun x : κ ⊕ ι → ℂ => x (Sum.inr j))
        (analyticAt_thHalf (hξ j)) (analyticAt_apply_pi _ ξ)
    exact analyticAt_const.add (analyticAt_const.mul h1)

lemma analyticAt_stripInv [Fintype κ] [Fintype ι] (hr : 0 < r) {x : κ ⊕ ι → ℂ} (hx : x ∈ polySet c₀ r) :
    AnalyticAt ℂ (stripInv c₀ r) x := by
  rw [analyticAt_pi_iff]
  rintro (k | j)
  · exact analyticAt_apply_pi _ x
  · show AnalyticAt ℂ (fun y : κ ⊕ ι → ℂ => thHalfInv ((y (Sum.inr j) - c₀ j) / r)) x
    have h1 : AnalyticAt ℂ (fun y : κ ⊕ ι → ℂ => (y (Sum.inr j) - c₀ j) / (r : ℂ)) x :=
      ((analyticAt_apply_pi (Sum.inr j) x).sub analyticAt_const).div analyticAt_const
        (Complex.ofReal_ne_zero.2 hr.ne')
    exact AnalyticAt.comp (g := thHalfInv)
      (f := fun y : κ ⊕ ι → ℂ => (y (Sum.inr j) - c₀ j) / (r : ℂ))
      (analyticAt_thHalfInv (norm_div_lt_one hr (hx j))) h1

/-! ### Exhaustion of the strip product by cubes -/

/-- The half-heights `π/2 · (1 - 1/(m+1))` of the rectangles exhausting the strip. -/
def stripHeight (m : ℕ) : ℝ := Real.pi / 2 * (1 - 1 / ((m : ℝ) + 1))

lemma stripHeight_nonneg (m : ℕ) : 0 ≤ stripHeight m := by
  unfold stripHeight
  have : 1 / ((m : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [m.cast_nonneg (α := ℝ)])
  have := Real.pi_pos
  nlinarith

lemma stripHeight_lt (m : ℕ) : stripHeight m < Real.pi / 2 := by
  unfold stripHeight
  have : 0 < 1 / ((m : ℝ) + 1) := by positivity
  have := Real.pi_pos
  nlinarith

lemma stripHeight_lt_succ (m : ℕ) : stripHeight m < stripHeight (m + 1) := by
  unfold stripHeight
  have h : 1 / ((((m + 1 : ℕ)) : ℝ) + 1) < 1 / ((m : ℝ) + 1) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    push_cast
    linarith
  have := Real.pi_pos
  nlinarith

lemma tendsto_stripHeight : Tendsto stripHeight atTop (𝓝 (Real.pi / 2)) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat.const_sub (1 : ℝ)).const_mul (Real.pi / 2)
  simp only [sub_zero, mul_one] at h
  exact h

/-- The imaginary half-heights of the rectangles of the `m`-th cube in each coordinate: `m + 1`
in the `κ` coordinates and `stripHeight m` in the `ι` coordinates. (The real half-width is
`m + 1` in every coordinate.) -/
def stripBound (m : ℕ) : κ ⊕ ι → ℝ := Sum.elim (fun _ => (m : ℝ) + 1) (fun _ => stripHeight m)

lemma stripBound_nonneg (m : ℕ) (k : κ ⊕ ι) : 0 ≤ stripBound m k := by
  rcases k with k | j
  · exact (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)
  · exact stripHeight_nonneg m

lemma stripBound_lt_succ (m : ℕ) (k : κ ⊕ ι) : stripBound m k < stripBound (m + 1) k := by
  rcases k with k | j
  · change (m : ℝ) + 1 < ((m + 1 : ℕ) : ℝ) + 1
    push_cast
    linarith
  · exact stripHeight_lt_succ m

/-- The cubes exhausting `ℂ^κ × strip^ι` for finite `κ` and finite `ι`, either possibly
empty. -/
def stripCube (m : ℕ) : Cube (κ ⊕ ι) where
  lo k := ⟨-((m : ℝ) + 1), -stripBound m k⟩
  hi k := ⟨(m : ℝ) + 1, stripBound m k⟩
  re_le _ := by
    change -((m : ℝ) + 1) ≤ (m : ℝ) + 1
    linarith [m.cast_nonneg (α := ℝ)]
  im_le k := by
    change -stripBound m k ≤ stripBound m k
    linarith [stripBound_nonneg (κ := κ) (ι := ι) m k]

lemma mem_stripCube {m : ℕ} {z : κ ⊕ ι → ℂ} :
    z ∈ (stripCube (κ := κ) (ι := ι) m).toSet ↔
      ∀ k, |(z k).re| ≤ (m : ℝ) + 1 ∧ |(z k).im| ≤ stripBound m k := by
  refine forall_congr' fun k => ?_
  change (-((m : ℝ) + 1) ≤ (z k).re ∧ (z k).re ≤ (m : ℝ) + 1 ∧
    -stripBound m k ≤ (z k).im ∧ (z k).im ≤ stripBound m k) ↔ _
  rw [abs_le, abs_le]
  tauto

lemma stripCube_subset_interior [Finite κ] [Finite ι] (m : ℕ) :
    (stripCube (κ := κ) (ι := ι) m).toSet ⊆ interior (stripCube (m + 1)).toSet := by
  let O : Set (κ ⊕ ι → ℂ) :=
    {z | ∀ k, |(z k).re| < (((m + 1 : ℕ) : ℝ) + 1) ∧ |(z k).im| < stripBound (m + 1) k}
  have hO : IsOpen O := by
    simp only [O, ofPred_forall, ofPred_and]
    exact isOpen_iInter_of_finite fun k => (isOpen_lt
      (continuous_abs.comp (Complex.continuous_re.comp (continuous_apply _)))
      continuous_const).inter (isOpen_lt
      (continuous_abs.comp (Complex.continuous_im.comp (continuous_apply _))) continuous_const)
  have hOsub : O ⊆ (stripCube (m + 1)).toSet := fun z hz =>
    mem_stripCube.2 fun k => ⟨(hz k).1.le, (hz k).2.le⟩
  intro z hz
  refine interior_maximal hOsub hO fun k => ?_
  obtain ⟨h1, h2⟩ := mem_stripCube.1 hz k
  refine ⟨lt_of_le_of_lt h1 ?_, lt_of_le_of_lt h2 (stripBound_lt_succ m k)⟩
  push_cast
  linarith

lemma stripCube_subset_stripSet [Fintype ι] (m : ℕ) :
    (stripCube (κ := κ) (ι := ι) m).toSet ⊆ (stripSet (κ := κ) (ι := ι) : Set (κ ⊕ ι → ℂ)) :=
  fun _ hz j => lt_of_le_of_lt (mem_stripCube.1 hz (Sum.inr j)).2 (stripHeight_lt m)

lemma exists_mem_stripCube [Finite κ] [Fintype ι] {ξ : κ ⊕ ι → ℂ}
    (hξ : ξ ∈ stripSet (κ := κ) (ι := ι)) :
    ∃ m, ξ ∈ (stripCube (κ := κ) (ι := ι) m).toSet := by
  have hev : ∀ᶠ m : ℕ in atTop, ∀ k, |(ξ k).re| ≤ (m : ℝ) + 1 ∧ |(ξ k).im| ≤ stripBound m k := by
    rw [eventually_all]
    intro k
    have hR : ∀ a : ℝ, ∀ᶠ m : ℕ in atTop, a ≤ (m : ℝ) + 1 := fun a => by
      obtain ⟨N, hN⟩ := exists_nat_ge a
      exact eventually_atTop.2 ⟨N, fun m hm => by
        have : (N : ℝ) ≤ m := Nat.cast_le.2 hm
        linarith⟩
    refine (hR |(ξ k).re|).and ?_
    rcases k with k | j
    · exact hR _
    · exact (tendsto_stripHeight.eventually (lt_mem_nhds (hξ j))).mono fun m hm => hm.le
  obtain ⟨m, hm⟩ := hev.exists
  exact ⟨m, mem_stripCube.2 hm⟩

end Langlands.Analysis.SeveralComplex.CartanCube
