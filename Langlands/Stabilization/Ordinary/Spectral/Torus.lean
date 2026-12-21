import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Complex.Circle
import Mathlib.Tactic

/-! # Separation of finite evaluations from Haar densities on parabolic components -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ComplexConjugate Pointwise

namespace Langlands.Stabilization.Ordinary.Spectral

/-- The common dominated convergence argument for multiplier powers. -/
theorem integral_mul_pow_tendsto_zero {T : Type*} [MeasurableSpace T] {μ : Measure T}
    {D m : T → ℂ} (hD : Integrable D μ) (hm : AEStronglyMeasurable m μ)
    (hlt : ∀ᵐ y ∂μ, ‖m y‖ < 1) :
    Tendsto (fun n : ℕ => ∫ y, D y * m y ^ n ∂μ) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n y => D y * m y ^ n) (f := fun _ => 0) (fun y => ‖D y‖)
    (fun n => hD.aestronglyMeasurable.mul (hm.pow n)) hD.norm
  rw [integral_zero] at h
  apply h
  · intro n
    filter_upwards [hlt] with y hy
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hy.le)
  · filter_upwards [hlt] with y hy
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hy).const_mul (D y)

/-- Each level of a nontrivial character of a connected group is Haar null. -/
theorem ae_character_ne {T : Type*} [Group T] [TopologicalSpace T] [IsTopologicalGroup T]
    [LocallyCompactSpace T] [PreconnectedSpace T] [MeasurableSpace T] [BorelSpace T]
    (μ : Measure T) [μ.IsHaarMeasure] [μ.InnerRegular] (χ : T →* Circle)
    (hc : Continuous χ) (hn : χ ≠ 1) (z : ℂ) : ∀ᵐ t ∂μ, (χ t : ℂ) ≠ z := by
  rw [ae_iff]
  simp only [not_not]
  by_contra h
  have hE := μ.div_mem_nhds_one_of_haar_pos {t | (χ t : ℂ) = z}
    (isClosed_eq (continuous_subtype_val.comp hc) continuous_const).measurableSet
    (pos_iff_ne_zero.mpr h)
  have ho : IsOpen (χ.ker : Set T) := by
    apply χ.ker.isOpen_of_mem_nhds (g := 1)
    refine Filter.mem_of_superset hE ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_div, div_eq_one]
    exact Subtype.ext (hx.trans hy.symm)
  have hcl : IsClopen (χ.ker : Set T) := ⟨isClosed_eq hc continuous_const, ho⟩
  have hu := hcl.eq_univ ⟨1, χ.ker.one_mem⟩
  exact hn (MonoidHom.ext fun t => MonoidHom.mem_ker.mp (show t ∈ (χ.ker : Set T) by simp [hu]))

namespace Torus

/-- On the unit circle this is the normalized square distance to `z`.
The inverse in the second factor gives a Laurent polynomial on the complexification. -/
def factor (z u : ℂ) : ℂ :=
  (u - z) * (u⁻¹ - conj z) * (Complex.ofReal ((1 + ‖z‖) ^ 2))⁻¹

theorem factor_on_circle {u : ℂ} (hu : ‖u‖ = 1) (z : ℂ) :
    factor z u = Complex.ofReal (‖u - z‖ ^ 2 / (1 + ‖z‖) ^ 2) := by
  rw [factor, Complex.inv_eq_conj hu, ← map_sub, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_div, div_eq_mul_inv]

variable {X W I : Type*} [Group W] [Fintype W] [MulAction W X] [Fintype I]

/-- A Weyl-invariant multiplier, equal to one at each of the points `a i`.
The character `χ` is taken in a direction trivial on the central twists. -/
def peak (W : Type*) [Group W] [Fintype W] [MulAction W X] (χ : X → ℂ) (a : I → X) : X → ℂ :=
  fun x => 1 - ∏ w : W, ∏ i, factor (χ (a i)) (χ (w • x))

variable (χ : X → ℂ) (a : I → X)

theorem peak_invariant (w : W) (x : X) : peak W χ a (w • x) = peak W χ a x := by
  unfold peak
  congr 1
  exact Fintype.prod_equiv (Equiv.mulRight w) _ _ (fun g => by simp [mul_smul])

variable (W) in
theorem peak_at (i : I) : peak W χ a (a i) = 1 := by
  unfold peak
  rw [sub_eq_self]
  apply Finset.prod_eq_zero (Finset.mem_univ (1 : W))
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [factor]

variable (W) in
theorem peak_mem (B : Subalgebra ℂ (X → ℂ))
    (hχ : ∀ w : W, (fun x => χ (w • x)) ∈ B)
    (hinv : ∀ w : W, (fun x => (χ (w • x))⁻¹) ∈ B) : peak W χ a ∈ B := by
  have hc (z : ℂ) : (fun _ : X => z) ∈ B := B.algebraMap_mem z
  have he : peak W χ a = 1 - ∏ w : W, ∏ i, (fun x => factor (χ (a i)) (χ (w • x))) := by
    ext x
    simp [peak, Finset.prod_apply]
  rw [he]
  exact B.sub_mem B.one_mem (B.prod_mem fun w _ => B.prod_mem fun i _ =>
    B.mul_mem (B.mul_mem (B.sub_mem (hχ w) (hc (χ (a i))))
      (B.sub_mem (hinv w) (hc (conj (χ (a i)))))) (hc _))

variable (W) in
theorem norm_peak_lt_one (x : X) (hu : ∀ w : W, ‖χ (w • x)‖ = 1)
    (hne : ∀ w : W, ∀ i, χ (w • x) ≠ χ (a i)) : ‖peak W χ a x‖ < 1 := by
  let d (w : W) (i : I) := ‖χ (w • x) - χ (a i)‖ ^ 2 / (1 + ‖χ (a i)‖) ^ 2
  have hd (w : W) (i : I) : 0 < d w i :=
    div_pos (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hne w i))) _) (by positivity)
  have hle (w : W) (i : I) : d w i ≤ 1 := by
    apply (div_le_one (by positivity : 0 < (1 + ‖χ (a i)‖) ^ 2)).mpr
    exact pow_le_pow_left₀ (norm_nonneg _) (by
      simpa only [hu w] using norm_sub_le (χ (w • x)) (χ (a i))) _
  have hp : 0 < ∏ w, ∏ i, d w i := Finset.prod_pos fun w _ => Finset.prod_pos fun i _ => hd w i
  have hb : ∏ w, ∏ i, d w i ≤ 1 := by
    refine Finset.prod_le_one₀ (fun w _ => ?_) (fun w _ => ?_)
    · exact (Finset.prod_pos fun i _ => hd w i).le
    · exact Finset.prod_le_one₀ (fun i _ => (hd w i).le) (fun i _ => hle w i)
  have he : peak W χ a x = Complex.ofReal (1 - ∏ w, ∏ i, d w i) := by
    simp only [peak, factor_on_circle (hu _), d, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_prod]
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hb)]
  exact sub_lt_self _ hp

variable {T : Type*} [Group T] [TopologicalSpace T] [IsTopologicalGroup T]
  [LocallyCompactSpace T] [PreconnectedSpace T] [MeasurableSpace T] [BorelSpace T]
  (μ : Measure T) [μ.IsHaarMeasure] [μ.InnerRegular] (e : T → X)

/-- The Weyl translates of the chosen monomial restrict to nonconstant affine
characters of the compact torus, allowing an arbitrary choice of origin. -/
def AffineCharacters (W : Type*) [Group W] [MulAction W X] (χ : X → ℂ) (e : T → X) : Prop :=
  ∀ w : W, ∃ (c : Circle) (ψ : T →* Circle), Continuous ψ ∧ ψ ≠ 1 ∧
    ∀ t, χ (w • e t) = (c : ℂ) * (ψ t : ℂ)

variable (W) in
theorem ae_norm_peak_lt_one (h : AffineCharacters W χ e) :
    ∀ᵐ t ∂μ, ‖peak W χ a (e t)‖ < 1 := by
  have hu (w : W) (t : T) : ‖χ (w • e t)‖ = 1 := by
    obtain ⟨c, ψ, _, _, he⟩ := h w
    rw [he, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one]
  have ha : ∀ᵐ t ∂μ, ∀ w : W, ∀ i, χ (w • e t) ≠ χ (a i) := by
    refine eventually_all.mpr fun w => eventually_all.mpr fun i => ?_
    obtain ⟨c, ψ, hc, hn, he⟩ := h w
    filter_upwards [ae_character_ne μ ψ hc hn (χ (a i) / (c : ℂ))] with t ht
    rw [he, mul_comm]
    exact fun hti => ht ((eq_div_iff (Circle.coe_ne_zero c)).mpr hti)
  filter_upwards [ha] with t ht
  exact norm_peak_lt_one W χ a (e t) (fun w => hu w t) ht

variable (W) in
omit [IsTopologicalGroup T] [LocallyCompactSpace T] [PreconnectedSpace T] in
theorem measurable_peak (h : AffineCharacters W χ e) :
    Measurable (fun t => peak W χ a (e t)) := by
  have hm (w : W) : Measurable (fun t => χ (w • e t)) := by
    obtain ⟨c, ψ, hc, _, he⟩ := h w
    simp_rw [he]
    exact (continuous_const.mul (continuous_subtype_val.comp hc)).measurable
  unfold peak factor
  refine measurable_const.sub (Finset.measurable_prod _ fun w _ =>
    Finset.measurable_prod _ fun i _ => ?_)
  exact (((hm w).sub measurable_const).mul ((hm w).inv.sub measurable_const)).mul measurable_const

/-- A finite sum of evaluations agreeing with an integrable density on a family
of tests closed under invariant Laurent multipliers vanishes on every test.
Points may be nonunitary. We use no regularity of the density beyond
integrability after multiplication by a test. -/
theorem sum_eq_zero_of_integral (W : Type*) [Group W] [Fintype W] [MulAction W X]
    (B : Subalgebra ℂ (X → ℂ)) (P : Set (X → ℂ)) (c : I → ℂ) (D : T → ℂ)
    (ha : AffineCharacters W χ e) (hχ : ∀ w : W, (fun x => χ (w • x)) ∈ B)
    (hi : ∀ w : W, (fun x => (χ (w • x))⁻¹) ∈ B)
    (hmul : ∀ f ∈ P, ∀ p ∈ B, (∀ (w : W) x, p (w • x) = p x) → f * p ∈ P)
    (heq : ∀ f ∈ P, ∑ i, c i * f (a i) = ∫ t, D t * f (e t) ∂μ)
    {f : X → ℂ} (hf : f ∈ P) (hint : Integrable (fun t => D t * f (e t)) μ) :
    ∑ i, c i * f (a i) = 0 := by
  have hl := integral_mul_pow_tendsto_zero hint
    (measurable_peak W χ a e ha).aestronglyMeasurable (ae_norm_peak_lt_one W χ a μ e ha)
  refine tendsto_nhds_unique (tendsto_const_nhds (f := (atTop : Filter ℕ))) ?_
  refine hl.congr' (Eventually.of_forall fun n => ?_)
  have hp := hmul f hf (peak W χ a ^ n) (B.pow_mem (peak_mem W χ a B hχ hi) n)
    (fun w x => by simp only [Pi.pow_apply, peak_invariant])
  simpa only [Pi.mul_apply, Pi.pow_apply, peak_at, one_pow, mul_one, mul_assoc] using
    (heq _ hp).symm

end Torus
end Langlands.Stabilization.Ordinary.Spectral
