import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Iterated translation differences and compact additive averages -/

noncomputable section

open MeasureTheory Set

namespace Langlands.Global

/-- The order-`n` difference of a sequence at zero, using subtraction of the forward shift. -/
def iteratedTranslationDifference : ℕ → (ℕ → ℂ) → ℂ
  | 0, f => f 0
  | n + 1, f => iteratedTranslationDifference n f -
      iteratedTranslationDifference n (fun j => f (j + 1))

/-- The order-`n` difference only uses samples from zero through `n`. -/
theorem iteratedTranslationDifference_congr {f g : ℕ → ℂ} {n : ℕ}
    (h : ∀ j ≤ n, f j = g j) :
    iteratedTranslationDifference n f = iteratedTranslationDifference n g := by
  induction n generalizing f g with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    rw [iteratedTranslationDifference, iteratedTranslationDifference,
      ih (fun j hj => h j (Nat.le_succ_of_le hj)),
      ih (fun j hj => h (j + 1) (Nat.succ_le_succ hj))]

/-- Integrable samples give an integrable iterated difference. -/
theorem integrable_iteratedTranslationDifference {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℂ} (h : ∀ j, Integrable (f j) μ) (n : ℕ) :
    Integrable (fun x => iteratedTranslationDifference n (fun j => f j x)) μ := by
  induction n generalizing f with
  | zero => exact h 0
  | succ n ih => exact (ih h).sub (ih (fun j => h (j + 1)))

/-- Iterated translation differences commute with integration of integrable samples. -/
theorem integral_iteratedTranslationDifference {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℂ} (h : ∀ j, Integrable (f j) μ) (n : ℕ) :
    (∫ x, iteratedTranslationDifference n (fun j => f j x) ∂μ) =
      iteratedTranslationDifference n (fun j => ∫ x, f j x ∂μ) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [iteratedTranslationDifference, integral_sub
      (integrable_iteratedTranslationDifference h n)
      (integrable_iteratedTranslationDifference (fun j => h (j + 1)) n),
      ih h, ih (fun j => h (j + 1))]

private theorem iteratedTranslationDifference_of_tail_zero {f : ℕ → ℂ}
    (hf : ∀ j, j ≠ 0 → f j = 0) (n : ℕ) : iteratedTranslationDifference n f = f 0 := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [iteratedTranslationDifference, ih hf, ih (fun j _ => hf (j + 1) (Nat.succ_ne_zero j))]
    rw [hf (0 + 1) (by decide), sub_zero]

/-- Averaging the differences along multiples of a single group element recovers `f 0` when
`f` has integral zero and multiplication by each positive integer is surjective. -/
theorem integral_iteratedTranslationDifference_nsmul {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure]
    [IsProbabilityMeasure μ] {f : G → ℂ} (hf : Continuous f) (hzero : ∫ x, f x ∂μ = 0)
    (hdiv : ∀ j : ℕ, j ≠ 0 → Function.Surjective (fun x : G => j • x)) (n : ℕ) :
    (∫ x, iteratedTranslationDifference n (fun j => f (j • x)) ∂μ) = f 0 := by
  have hcont (j : ℕ) : Continuous (fun x : G => j • x) := continuous_id.const_smul j
  have hint (j : ℕ) : Integrable (fun x : G => f (j • x)) μ :=
    (hf.comp (hcont j)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_iteratedTranslationDifference hint,
    iteratedTranslationDifference_of_tail_zero (fun j hj => ?_) n]
  · simp
  · have hm : MeasurePreserving (nsmulAddMonoidHom (α := G) j) μ μ :=
      AddMonoidHom.measurePreserving (hcont j) (hdiv j hj) rfl
    change (∫ x, f (nsmulAddMonoidHom j x) ∂μ) = 0
    rw [← integral_map (f := f) hm.measurable.aemeasurable, hm.map_eq, hzero]
    exact hm.map_eq.symm ▸ hf.aestronglyMeasurable

private theorem hasDerivAt_iteratedTranslationDifference {f f' : ℝ → ℂ}
    (h : ∀ t, HasDerivAt f (f' t) t) (n : ℕ) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s => iteratedTranslationDifference n (fun j => f (s + (j + k : ℕ))))
      (iteratedTranslationDifference n (fun j => f' (t + (j + k : ℕ)))) t := by
  induction n generalizing k with
  | zero =>
    have hs : HasDerivAt (fun s : ℝ => s + (k : ℝ)) 1 t :=
      (hasDerivAt_id t).add_const (k : ℝ)
    simpa [iteratedTranslationDifference, Function.comp_def] using
      (h (t + (k : ℝ))).scomp t hs
  | succ n ih =>
    simpa only [iteratedTranslationDifference, Pi.sub_def, Nat.add_assoc, Nat.add_comm 1 k] using
      (ih k).sub (ih (k + 1))

/-- A bound for the `n`th derivative on an interval of length `n` bounds the order-`n`
difference of samples at unit spacing on that interval. -/
theorem norm_iteratedTranslationDifference_le (f : ℕ → ℝ → ℂ)
    (hf : ∀ j t, HasDerivAt (f j) (f (j + 1) t) t) (n : ℕ) (t B : ℝ)
    (hB : ∀ s ∈ Icc t (t + n), ‖f n s‖ ≤ B) :
    ‖iteratedTranslationDifference n (fun j => f 0 (t + j))‖ ≤ B := by
  induction n generalizing f t with
  | zero =>
    simpa [iteratedTranslationDifference] using hB t (by simp)
  | succ n ih =>
    let g (s : ℝ) := iteratedTranslationDifference n (fun j => f 0 (s + j))
    have hder (s : ℝ) :
        HasDerivAt g (iteratedTranslationDifference n (fun j => f 1 (s + j))) s := by
      simpa only [g, add_zero, Nat.zero_add] using
        hasDerivAt_iteratedTranslationDifference (hf 0) n 0 s
    have hb (s : ℝ) (hs : s ∈ Ico t (t + 1)) :
        ‖iteratedTranslationDifference n (fun j => f 1 (s + j))‖ ≤ B := by
      refine ih (fun j => f (j + 1)) (fun j y => by
        simpa [Nat.add_comm] using hf (j + 1) y) s (fun y hy => hB y ?_)
      refine ⟨hs.1.trans hy.1, hy.2.trans ?_⟩
      rw [Nat.cast_succ]
      linarith [hs.2]
    have hseg := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s _ => (hder s).hasDerivWithinAt) hb (t + 1) (right_mem_Icc.mpr (by linarith))
    simpa only [iteratedTranslationDifference, norm_sub_rev, g, Nat.cast_add, Nat.cast_one,
      ← add_assoc, add_right_comm t, add_sub_cancel_left, mul_one] using hseg

end Langlands.Global
