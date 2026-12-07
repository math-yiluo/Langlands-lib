import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Functionals bounded by finitely many supremum norms are sums of integrals

Let `X` be a compact Hausdorff space with its Borel σ-algebra, `V` a complex vector space, `L_i`
(`i` in a finite type) complex-linear maps from `V` to `C(X, ℂ)` and `Φ` a complex-linear
functional on `V` with `|Φ v| ≤ C · B` whenever `|L_i v| ≤ B` on `X` for every `i`. Then `Φ` is a
combination, with the four coefficients `1, -1, -i, i`, of integrals of the `L_i v` against finite
measures on `X`. The proof extends the real part of `Φ` by the dominated Hahn–Banach theorem to a
positive functional on finitely many copies of `C(X, ℝ)` and represents each copy by the
Riesz–Markov–Kakutani theorem. See the paired Markdown.
-/

noncomputable section

open MeasureTheory

namespace Langlands.Analysis.FiniteMeasureRepresentation

variable {X : Type*} [TopologicalSpace X]

/-- The coefficients `1, -1, -i, i` of the four measures attached to each map. -/
def coeff : Fin 4 → ℂ := ![1, -1, -Complex.I, Complex.I]

/-- The real coordinates `Re z, -Re z, Im z, -Im z` of a complex number. -/
def part (s : Fin 4) (z : ℂ) : ℝ :=
  match s with
  | 0 => z.re
  | 1 => -z.re
  | 2 => z.im
  | 3 => -z.im

@[simp] theorem part_zero (z : ℂ) : part 0 z = z.re := rfl
@[simp] theorem part_one (z : ℂ) : part 1 z = -z.re := rfl
@[simp] theorem part_two (z : ℂ) : part 2 z = z.im := rfl
@[simp] theorem part_three (z : ℂ) : part 3 z = -z.im := rfl

theorem continuous_part (s : Fin 4) : Continuous (part s) := by
  fin_cases s
  · exact Complex.continuous_re
  · exact Complex.continuous_re.neg
  · exact Complex.continuous_im
  · exact Complex.continuous_im.neg

theorem part_add (s : Fin 4) (z w : ℂ) : part s (z + w) = part s z + part s w := by
  fin_cases s <;> simp <;> ring

theorem part_ofReal_mul (s : Fin 4) (c : ℝ) (z : ℂ) : part s (c * z) = c * part s z := by
  fin_cases s <;> simp

/-- Composition of a continuous complex function with a real coordinate. -/
def partMap (s : Fin 4) : C(X, ℂ) →ₗ[ℝ] C(X, ℝ) where
  toFun f := ⟨fun x => part s (f x), (continuous_part s).comp f.continuous⟩
  map_add' f g := by ext x; exact part_add s _ _
  map_smul' c f := by
    ext x
    change part s ((c : ℂ) * f x) = c * part s (f x)
    exact part_ofReal_mul s c (f x)

@[simp]
theorem partMap_apply (s : Fin 4) (f : C(X, ℂ)) (x : X) : partMap s f x = part s (f x) := rfl

/-- The positive parts of a family of real continuous functions. -/
def posPart {J : Type*} (y : J → C(X, ℝ)) : J → C(X, ℝ) := fun j => y j ⊔ 0

theorem posPart_apply {J : Type*} (y : J → C(X, ℝ)) (j : J) (x : X) :
    posPart y j x = max (y j x) 0 := rfl

theorem posPart_zero {J : Type*} : posPart (0 : J → C(X, ℝ)) = 0 := by
  funext j; ext x; simp [posPart_apply]

variable [CompactSpace X]

theorem le_norm_posPart {J : Type*} [Fintype J] (y : J → C(X, ℝ)) (j : J) (x : X) :
    y j x ≤ ‖posPart y‖ := by
  calc y j x ≤ max (y j x) 0 := le_max_left _ _
    _ = ‖posPart y j x‖ := by
        rw [posPart_apply, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    _ ≤ ‖posPart y j‖ := ContinuousMap.norm_coe_le_norm _ _
    _ ≤ ‖posPart y‖ := norm_le_pi_norm (posPart y) j

theorem norm_posPart_add_le {J : Type*} [Fintype J] (y w : J → C(X, ℝ)) :
    ‖posPart (y + w)‖ ≤ ‖posPart y‖ + ‖posPart w‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
  rw [posPart_apply, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  refine max_le ?_ (by positivity)
  have h1 := le_norm_posPart y j x
  have h2 := le_norm_posPart w j x
  simp only [Pi.add_apply, ContinuousMap.add_apply]
  linarith

omit [CompactSpace X] in
theorem posPart_smul {J : Type*} {c : ℝ} (hc : 0 ≤ c) (y : J → C(X, ℝ)) :
    posPart (c • y) = c • posPart y := by
  funext j; ext x
  simp only [posPart_apply, Pi.smul_apply, ContinuousMap.smul_apply, smul_eq_mul]
  rw [mul_max_of_nonneg _ _ hc, mul_zero]

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

/-- The inclusion of compactly supported continuous functions into continuous functions. -/
def toContinuous : CompactlySupportedContinuousMap X ℝ →ₗ[ℝ] C(X, ℝ) where
  toFun f := f.toContinuousMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A real-linear functional on `C(X, ℝ)` that is nonnegative on nonnegative functions is
integration against a finite measure. -/
theorem exists_measure_of_nonneg (Λ : C(X, ℝ) →ₗ[ℝ] ℝ) (hΛ : ∀ g, 0 ≤ g → 0 ≤ Λ g) :
    ∃ μ : Measure X, IsFiniteMeasure μ ∧ ∀ g : C(X, ℝ), ∫ x, g x ∂μ = Λ g := by
  let Λc := PositiveLinearMap.mk₀ (Λ ∘ₗ toContinuous) fun f hf => hΛ _ hf
  refine ⟨RealRMK.rieszMeasure Λc, inferInstance, fun g => ?_⟩
  have h := RealRMK.integral_rieszMeasure Λc (CompactlySupportedContinuousMap.continuousMapEquiv g)
  exact h

omit [TopologicalSpace X] [CompactSpace X] [T2Space X] [BorelSpace X] in
theorem integral_complex_re {μ : Measure X} {f : X → ℂ} (hf : Integrable f μ) :
    ∫ x, (f x).re ∂μ = (∫ x, f x ∂μ).re := by
  have := integral_re (𝕜 := ℂ) hf
  simpa using this

omit [TopologicalSpace X] [CompactSpace X] [T2Space X] [BorelSpace X] in
theorem integral_complex_im {μ : Measure X} {f : X → ℂ} (hf : Integrable f μ) :
    ∫ x, (f x).im ∂μ = (∫ x, f x ∂μ).im := by
  have := integral_im (𝕜 := ℂ) hf
  simpa using this

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ι : Type*}

/-- The real coordinates of the values of the maps `L i`. -/
def realCoordinates (L : ι → V →ₗ[ℂ] C(X, ℂ)) : V →ₗ[ℝ] (ι × Fin 4 → C(X, ℝ)) where
  toFun v j := partMap j.2 (L j.1 v)
  map_add' v w := by funext j; simp
  map_smul' c v := by
    funext j
    have : c • v = (c : ℂ) • v := rfl
    ext x
    simp only [this, map_smul, partMap_apply, RingHom.id_apply, Pi.smul_apply,
      ContinuousMap.smul_apply, smul_eq_mul]
    exact part_ofReal_mul j.2 c _

omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem realCoordinates_apply (L : ι → V →ₗ[ℂ] C(X, ℂ)) (v : V) (i : ι) (s : Fin 4) (x : X) :
    realCoordinates L v (i, s) x = part s (L i v x) := rfl

/-- **Finite-measure representation.** A complex-linear functional bounded by a constant times
the supremum norms of finitely many continuous functions `L i v` is a combination, with the
coefficients `coeff`, of integrals of the `L i v` against finite measures. -/
theorem exists_measures [Fintype ι] (L : ι → V →ₗ[ℂ] C(X, ℂ)) (Φ : V →ₗ[ℂ] ℂ) (C : ℝ)
    (hΦ : ∀ v B, (∀ i x, ‖L i v x‖ ≤ B) → ‖Φ v‖ ≤ C * B) :
    ∃ ν : ι → Fin 4 → Measure X, (∀ i s, IsFiniteMeasure (ν i s)) ∧
      ∀ v, Φ v = ∑ i, ∑ s, coeff s * ∫ x, L i v x ∂(ν i s) := by
  classical
  set Z := realCoordinates (X := X) L with hZdef
  -- the real part of `Φ`
  let ℓ : V →ₗ[ℝ] ℝ := Complex.reLm ∘ₗ Φ.restrictScalars ℝ
  have hℓ : ∀ v, ℓ v = (Φ v).re := fun v => rfl
  -- pointwise control of `L i v` by the positive parts of its real coordinates
  have hbound : ∀ v i x, ‖L i v x‖ ≤ 2 * ‖posPart (Z v)‖ := by
    intro v i x
    have h0 := le_norm_posPart (Z v) (i, 0) x
    have h1 := le_norm_posPart (Z v) (i, 1) x
    have h2 := le_norm_posPart (Z v) (i, 2) x
    have h3 := le_norm_posPart (Z v) (i, 3) x
    simp only [hZdef, realCoordinates_apply, part_zero, part_one, part_two, part_three]
      at h0 h1 h2 h3
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have hr : |(L i v x).re| ≤ ‖posPart (Z v)‖ := abs_le.2 ⟨by linarith, h0⟩
    have hi : |(L i v x).im| ≤ ‖posPart (Z v)‖ := abs_le.2 ⟨by linarith, h2⟩
    linarith
  -- the kernel of the coordinates lies in the kernel of `ℓ`
  have hker : LinearMap.ker Z ≤ LinearMap.ker ℓ := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have h := hΦ v 0 (fun i x => by
      have := hbound v i x
      rwa [hv, posPart_zero, norm_zero, mul_zero] at this)
    rw [mul_zero, norm_le_zero_iff] at h
    rw [hℓ, h, Complex.zero_re]
  let f : (ι × Fin 4 → C(X, ℝ)) →ₗ.[ℝ] ℝ :=
    ⟨LinearMap.range Z, ((LinearMap.ker Z).liftQ ℓ hker) ∘ₗ
      (Z.quotKerEquivRange.symm : LinearMap.range Z →ₗ[ℝ] V ⧸ LinearMap.ker Z)⟩
  have hf : ∀ v, f ⟨Z v, LinearMap.mem_range_self Z v⟩ = ℓ v := by
    intro v
    change (LinearMap.ker Z).liftQ ℓ hker (Z.quotKerEquivRange.symm _) = ℓ v
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  -- the dominating sublinear functional
  let c : ℝ := 2 * max C 0
  let N : (ι × Fin 4 → C(X, ℝ)) → ℝ := fun y => c * ‖posPart y‖
  have hN_hom : ∀ a : ℝ, 0 < a → ∀ y, N (a • y) = a * N y := by
    intro a ha y
    simp only [N, posPart_smul ha.le, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    ring
  have hN_add : ∀ y w, N (y + w) ≤ N y + N w := by
    intro y w
    have hc : 0 ≤ c := by positivity
    simp only [N, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_posPart_add_le y w) hc
  have hfN : ∀ y : f.domain, f y ≤ N y := by
    rintro ⟨y, v, rfl⟩
    rw [hf v, hℓ]
    have hB := hΦ v _ (hbound v)
    calc (Φ v).re ≤ ‖Φ v‖ := Complex.re_le_norm _
      _ ≤ C * (2 * ‖posPart (Z v)‖) := hB
      _ ≤ max C 0 * (2 * ‖posPart (Z v)‖) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = N (Z v) := by simp only [N, c]; ring
  obtain ⟨Λ, hΛf, hΛN⟩ := exists_extension_of_le_sublinear f N hN_hom hN_add hfN
  have hΛZ : ∀ v, Λ (Z v) = ℓ v := fun v => (hΛf ⟨Z v, LinearMap.mem_range_self Z v⟩).trans (hf v)
  -- coordinate functionals are positive
  let Λj : ι × Fin 4 → C(X, ℝ) →ₗ[ℝ] ℝ := fun j => Λ ∘ₗ LinearMap.single ℝ (fun _ => C(X, ℝ)) j
  have hpos : ∀ j g, 0 ≤ g → 0 ≤ Λj j g := by
    intro j g hg
    have hzero : posPart (Pi.single j (-g) : ι × Fin 4 → C(X, ℝ)) = 0 := by
      funext j'; ext x
      rw [posPart_apply]
      by_cases hj : j' = j
      · subst hj
        simp only [Pi.single_eq_same, ContinuousMap.neg_apply, Pi.zero_apply,
          ContinuousMap.zero_apply]
        exact max_eq_right (neg_nonpos.2 (hg x))
      · simp [Pi.single_eq_of_ne hj]
    have h := hΛN (Pi.single j (-g))
    simp only [N, hzero, norm_zero, mul_zero] at h
    have hneg : Λ (Pi.single j (-g)) = -Λj j g := by
      simp only [Λj, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_single,
        Pi.single_neg, map_neg]
    linarith
  choose μ hμfin hμ using fun j => exists_measure_of_nonneg (Λj j) (hpos j)
  have hΛsum : ∀ y, Λ y = ∑ j, ∫ x, y j x ∂(μ j) := by
    intro y
    conv_lhs => rw [← Finset.univ_sum_single y]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hμ j]
    rfl
  refine ⟨fun i s => μ (i, s), fun i s => hμfin (i, s), fun v => ?_⟩
  have hint : ∀ (u : V) (i : ι) (s : Fin 4), Integrable (fun x => L i u x) (μ (i, s)) :=
    fun u i s => (L i u).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  -- `ℓ` as a sum of real and imaginary parts of the integrals
  have hℓint : ∀ u, ℓ u = ∑ i, (((∫ x, L i u x ∂μ (i, 0)).re - (∫ x, L i u x ∂μ (i, 1)).re) +
      ((∫ x, L i u x ∂μ (i, 2)).im - (∫ x, L i u x ∂μ (i, 3)).im)) := by
    intro u
    rw [← hΛZ, hΛsum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_four]
    simp only [hZdef, realCoordinates_apply, part_zero, part_one, part_two, part_three,
      integral_neg]
    rw [integral_complex_re (hint u i 0), integral_complex_re (hint u i 1),
      integral_complex_im (hint u i 2), integral_complex_im (hint u i 3)]
    ring
  have hIv : ∀ i s, ∫ x, L i (Complex.I • v) x ∂μ (i, s) = Complex.I * ∫ x, L i v x ∂μ (i, s) := by
    intro i s
    rw [map_smul]
    simp only [ContinuousMap.smul_apply, smul_eq_mul]
    exact integral_const_mul _ _
  have hΦv : Φ v = (ℓ v : ℂ) - Complex.I * (ℓ (Complex.I • v) : ℂ) := by
    rw [hℓ, hℓ, map_smul, smul_eq_mul]
    apply Complex.ext <;> simp
  rw [hΦv, hℓint, hℓint]
  simp only [hIv]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_four]
  simp only [coeff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three]
  apply Complex.ext <;> simp <;> ring

end Langlands.Analysis.FiniteMeasureRepresentation
