import Langlands.HarmonicAnalysis.TorusFourierSynthesis
import Langlands.HarmonicAnalysis.TorusFourierInversion

/-! # Fourier coefficients of lattice-periodic functions

Let `E` be a real normed space with a basis `b` indexed by a finite type `J`, and let
`Λ = ⨁ⱼ ℤ bⱼ` be the lattice it spans. A `Λ`-periodic function `g : E → ℂ` descends to the
torus `J → Circle` through the angle coordinates `x ↦ ∑ⱼ (xⱼ / 2π) bⱼ`. This file transfers the
Library's Fourier analysis on the torus (`Langlands.HarmonicAnalysis.TorusFourier`) to such
functions: the Fourier coefficient of a directional derivative, uniqueness, summability of
the moments of the coefficients of a smooth function, and Fourier synthesis from rapidly
decreasing coefficients. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Complex Set Filter Topology Module
open Langlands.Plancherel (IsSmoothFiniteTorusFunction finiteTorusExp
  isOpenQuotientMap_finiteTorusExp)
open Langlands.HarmonicAnalysis.TorusFourier
open scoped ContDiff ComplexConjugate

namespace Langlands.Analysis.PeriodicFourier

variable {J : Type*} [Fintype J] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The lattice point `∑ⱼ mⱼ bⱼ` with integer coordinates `m`. -/
def latticePoint (b : Basis J ℝ E) (m : J → ℤ) : E :=
  ∑ j, (m j : ℝ) • b j

/-- `g` is periodic under the lattice spanned by the basis `b`. -/
def IsPeriodic {F : Type*} (b : Basis J ℝ E) (g : E → F) : Prop :=
  ∀ (m : J → ℤ) (z : E), g (z + latticePoint b m) = g z

/-- The angle coordinates: `x ↦ ∑ⱼ (xⱼ / 2π) bⱼ`, a continuous real linear map. -/
def angleMap (b : Basis J ℝ E) : (J → ℝ) →L[ℝ] E :=
  (2 * Real.pi)⁻¹ • ∑ j, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ) j).smulRight (b j)

theorem angleMap_apply (b : Basis J ℝ E) (x : J → ℝ) :
    angleMap b x = (2 * Real.pi)⁻¹ • ∑ j, x j • b j := by
  simp [angleMap]

theorem angleMap_add_lattice (b : Basis J ℝ E) (x : J → ℝ) (m : J → ℤ) :
    angleMap b (fun j => x j + m j * (2 * Real.pi)) = angleMap b x + latticePoint b m := by
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  simp only [angleMap_apply, latticePoint, add_smul, Finset.sum_add_distrib, smul_add,
    Finset.smul_sum, smul_smul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  field_simp

/-- The angle coordinates of `z`, `2π` times its coordinates in the basis `b`. -/
def angleCoords (b : Basis J ℝ E) (z : E) : J → ℝ :=
  fun j => 2 * Real.pi * b.repr z j

theorem angleMap_angleCoords (b : Basis J ℝ E) (z : E) : angleMap b (angleCoords b z) = z := by
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  rw [angleMap_apply, Finset.smul_sum]
  conv_rhs => rw [← b.sum_repr z]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, angleCoords]
  congr 1
  field_simp

/-- The function on the torus `J → Circle` induced by `g`: evaluate `g` at the angle
coordinates given by the arguments of the components. -/
def torusLift (b : Basis J ℝ E) (g : E → ℂ) (w : J → Circle) : ℂ :=
  g (angleMap b fun j => arg (w j))

theorem torusLift_finiteTorusExp (b : Basis J ℝ E) {g : E → ℂ} (hg : IsPeriodic b g)
    (x : J → ℝ) : torusLift b g (finiteTorusExp x) = g (angleMap b x) := by
  have h : ∀ j, ∃ m : ℤ, arg ((finiteTorusExp x) j : ℂ) = x j + m * (2 * Real.pi) := by
    intro j
    exact Circle.exp_eq_exp.1 (Circle.exp_arg ((finiteTorusExp x) j))
  choose m hm using h
  unfold torusLift
  rw [show (fun j => arg ((finiteTorusExp x) j : ℂ)) = fun j => x j + m j * (2 * Real.pi) from
    funext hm, angleMap_add_lattice, hg]

theorem torusLift_comp_finiteTorusExp (b : Basis J ℝ E) {g : E → ℂ} (hg : IsPeriodic b g) :
    torusLift b g ∘ finiteTorusExp = g ∘ angleMap b :=
  funext fun x => torusLift_finiteTorusExp b hg x

theorem continuous_torusLift (b : Basis J ℝ E) {g : E → ℂ} (hg : IsPeriodic b g)
    (hc : Continuous g) : Continuous (torusLift b g) := by
  rw [(isOpenQuotientMap_finiteTorusExp J).isQuotientMap.continuous_iff,
    torusLift_comp_finiteTorusExp b hg]
  exact hc.comp (angleMap b).continuous

theorem isSmooth_torusLift (b : Basis J ℝ E) {g : E → ℂ} (hg : IsPeriodic b g)
    (hs : ContDiff ℝ ∞ g) : IsSmoothFiniteTorusFunction (torusLift b g) := by
  unfold IsSmoothFiniteTorusFunction
  rw [torusLift_comp_finiteTorusExp b hg]
  exact hs.comp (angleMap b).contDiff

theorem isPeriodic_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F}
    {b : Basis J ℝ E} (hg : IsPeriodic b g) : IsPeriodic b (fderiv ℝ g) := by
  intro m z
  rw [← fderiv_comp_add_right]
  congr 1
  funext w
  exact hg m w

theorem isPeriodic_fderiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F}
    {b : Basis J ℝ E} (hg : IsPeriodic b g) (c : E) : IsPeriodic b (fun z => fderiv ℝ g z c) := by
  intro m z
  simp only [isPeriodic_fderiv hg m z]

theorem IsPeriodic.add {F : Type*} [Add F] {g₁ g₂ : E → F} {b : Basis J ℝ E}
    (h₁ : IsPeriodic b g₁) (h₂ : IsPeriodic b g₂) : IsPeriodic b (fun z => g₁ z + g₂ z) := by
  intro m z
  simp only [h₁ m z, h₂ m z]

theorem IsPeriodic.sub {F : Type*} [Sub F] {g₁ g₂ : E → F} {b : Basis J ℝ E}
    (h₁ : IsPeriodic b g₁) (h₂ : IsPeriodic b g₂) : IsPeriodic b (fun z => g₁ z - g₂ z) := by
  intro m z
  simp only [h₁ m z, h₂ m z]

theorem IsPeriodic.comp {F G : Type*} {g : E → F} {b : Basis J ℝ E} (hg : IsPeriodic b g)
    (φ : F → G) : IsPeriodic b (fun z => φ (g z)) := by
  intro m z
  simp only [hg m z]

theorem isPeriodic_const {F : Type*} (b : Basis J ℝ E) (a : F) :
    IsPeriodic b (fun _ : E => a) :=
  fun _ _ => rfl

section Derivative

variable [DecidableEq J]

/-- The partial derivatives of the torus function induced by a smooth periodic function are
induced by `(2π)⁻¹` times its directional derivatives along the basis vectors. -/
theorem torusPartialDeriv_torusLift (b : Basis J ℝ E) {g : E → ℂ} (hg : IsPeriodic b g)
    (hs : ContDiff ℝ ∞ g) (j : J) :
    torusPartialDeriv j (torusLift b g) =
      torusLift b (fun z => ((2 * Real.pi : ℝ)⁻¹ : ℂ) * fderiv ℝ g z (b j)) := by
  funext w
  obtain ⟨x, rfl⟩ := (isOpenQuotientMap_finiteTorusExp J).surjective w
  have hper : IsPeriodic b (fun z => ((2 * Real.pi : ℝ)⁻¹ : ℂ) * fderiv ℝ g z (b j)) :=
    (isPeriodic_fderiv_apply hg (b j)).comp (fun a => ((2 * Real.pi : ℝ)⁻¹ : ℂ) * a)
  rw [torusPartialDeriv_finiteTorusExp (isSmooth_torusLift b hg hs),
    torusLift_finiteTorusExp b hper, torusLift_comp_finiteTorusExp b hg]
  have hd : DifferentiableAt ℝ g (angleMap b x) := hs.differentiable (by simp) _
  rw [fderiv_comp x hd (angleMap b).differentiableAt, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.fderiv]
  have hsingle : angleMap b (Pi.single j 1) = (2 * Real.pi)⁻¹ • b j := by
    rw [angleMap_apply]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij]
    · intro h
      exact absurd (Finset.mem_univ j) h
  rw [hsingle, map_smul, Complex.real_smul]
  push_cast
  ring

end Derivative

section Coefficients

variable (μ : Measure (J → Circle))

/-- The Fourier coefficient at `n` of a periodic function: the coefficient of the induced
torus function, `∫ g̃ χₙ dμ`. -/
def coeff (b : Basis J ℝ E) (g : E → ℂ) (n : J → ℤ) : ℂ :=
  torusFourierCoeff μ (torusLift b g) n

/-- The real linear form `c ↦ ∑ⱼ nⱼ cⱼ`, where `cⱼ` are the coordinates of `c` in the basis
`b`: the frequency of the character `z ↦ e^{2π i ∑ nⱼ zⱼ}`. -/
def freq (b : Basis J ℝ E) (n : J → ℤ) : E →ₗ[ℝ] ℝ :=
  ∑ j, (n j : ℝ) • b.coord j

theorem freq_apply (b : Basis J ℝ E) (n : J → ℤ) (c : E) :
    freq b n c = ∑ j, (n j : ℝ) * b.repr c j := by
  simp [freq]

theorem freq_basis [DecidableEq J] (b : Basis J ℝ E) (n : J → ℤ) (j : J) :
    freq b n (b j) = n j := by
  rw [freq_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Basis.repr_self, Ne.symm hij]
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem coeff_const_mul (b : Basis J ℝ E) (a : ℂ) (g : E → ℂ) (n : J → ℤ) :
    coeff μ b (fun z => a * g z) n = a * coeff μ b g n := by
  unfold coeff torusFourierCoeff torusLift
  simp_rw [mul_assoc]
  exact integral_const_mul a _

variable [IsFiniteMeasure μ]

theorem coeff_finset_sum (b : Basis J ℝ E) {ι : Type*} (s : Finset ι) (g : ι → E → ℂ)
    (hg : ∀ i ∈ s, IsPeriodic b (g i)) (hc : ∀ i ∈ s, Continuous (g i)) (n : J → ℤ) :
    coeff μ b (fun z => ∑ i ∈ s, g i z) n = ∑ i ∈ s, coeff μ b (g i) n := by
  unfold coeff torusFourierCoeff
  have h : ∀ w, torusLift b (fun z => ∑ i ∈ s, g i z) w * torusCharacter n w =
      ∑ i ∈ s, torusLift b (g i) w * torusCharacter n w := by
    intro w
    simp only [torusLift, Finset.sum_mul]
  simp_rw [h]
  exact integral_finsetSum s fun i hi =>
    integrable_mul_torusCharacter μ (continuous_torusLift b (hg i hi) (hc i hi)) n

theorem coeff_add (b : Basis J ℝ E) {g₁ g₂ : E → ℂ} (hp₁ : IsPeriodic b g₁)
    (hp₂ : IsPeriodic b g₂) (hc₁ : Continuous g₁) (hc₂ : Continuous g₂) (n : J → ℤ) :
    coeff μ b (fun z => g₁ z + g₂ z) n = coeff μ b g₁ n + coeff μ b g₂ n := by
  unfold coeff torusFourierCoeff
  simp only [torusLift, add_mul]
  exact integral_add (integrable_mul_torusCharacter μ (continuous_torusLift b hp₁ hc₁) n)
    (integrable_mul_torusCharacter μ (continuous_torusLift b hp₂ hc₂) n)

theorem coeff_sub (b : Basis J ℝ E) {g₁ g₂ : E → ℂ} (hp₁ : IsPeriodic b g₁)
    (hp₂ : IsPeriodic b g₂) (hc₁ : Continuous g₁) (hc₂ : Continuous g₂) (n : J → ℤ) :
    coeff μ b (fun z => g₁ z - g₂ z) n = coeff μ b g₁ n - coeff μ b g₂ n := by
  unfold coeff torusFourierCoeff
  simp only [torusLift, sub_mul]
  exact integral_sub (integrable_mul_torusCharacter μ (continuous_torusLift b hp₁ hc₁) n)
    (integrable_mul_torusCharacter μ (continuous_torusLift b hp₂ hc₂) n)

omit [IsFiniteMeasure μ] in
theorem coeff_const [μ.IsMulLeftInvariant] (b : Basis J ℝ E) (a : ℂ) (n : J → ℤ) :
    coeff μ b (fun _ => a) n = if n = 0 then (μ.real univ : ℂ) * a else 0 := by
  unfold coeff torusFourierCoeff torusLift
  simp_rw [mul_comm a]
  rw [integral_mul_const, integral_torusCharacter]
  split_ifs <;> simp

/-- **Uniqueness**: a continuous periodic function all of whose Fourier coefficients vanish
is zero. -/
theorem eq_zero_of_coeff_eq_zero [μ.IsOpenPosMeasure] (b : Basis J ℝ E) {g : E → ℂ}
    (hp : IsPeriodic b g) (hc : Continuous g) (h0 : ∀ n, coeff μ b g n = 0) : g = 0 := by
  have h := eq_zero_of_torusFourierCoeff_eq_zero μ (continuous_torusLift b hp hc) h0
  funext z
  have := congrFun h (finiteTorusExp (angleCoords b z))
  rwa [torusLift_finiteTorusExp b hp, angleMap_angleCoords] at this

variable [DecidableEq J] [μ.IsMulLeftInvariant]

/-- **Fourier coefficients of directional derivatives**: for a smooth periodic `g`,
the coefficient of `z ↦ Dg(z) c` at `n` is `-2π i ⟨n, c⟩` times that of `g`. -/
theorem coeff_fderiv (b : Basis J ℝ E) {g : E → ℂ} (hp : IsPeriodic b g)
    (hs : ContDiff ℝ ∞ g) (c : E) (n : J → ℤ) :
    coeff μ b (fun z => fderiv ℝ g z c) n =
      -(2 * Real.pi * I * freq b n c) * coeff μ b g n := by
  have hj : ∀ j, coeff μ b (fun z => fderiv ℝ g z (b j)) n =
      -(2 * Real.pi * I * n j) * coeff μ b g n := by
    intro j
    have h1 := torusFourierCoeff_torusPartialDeriv μ (isSmooth_torusLift b hp hs) j n
    rw [torusPartialDeriv_torusLift b hp hs j] at h1
    change coeff μ b (fun z => ((2 * Real.pi : ℝ)⁻¹ : ℂ) * fderiv ℝ g z (b j)) n =
      -((n j : ℂ) * I) * coeff μ b g n at h1
    rw [coeff_const_mul] at h1
    have hπ : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
      have : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      exact_mod_cast this
    have h2 : coeff μ b (fun z => fderiv ℝ g z (b j)) n =
        ((2 * Real.pi : ℝ) : ℂ) * (-((n j : ℂ) * I) * coeff μ b g n) := by
      rw [← h1, ← mul_assoc, mul_inv_cancel₀ hπ, one_mul]
    rw [h2]
    push_cast
    ring
  have hexp : (fun z => fderiv ℝ g z c) =
      fun z => ∑ j, ((b.repr c j : ℝ) : ℂ) * fderiv ℝ g z (b j) := by
    funext z
    calc fderiv ℝ g z c = fderiv ℝ g z (∑ j, b.repr c j • b j) := by rw [b.sum_repr]
      _ = _ := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, Complex.real_smul]
  have hcont : ∀ j, Continuous fun z => fderiv ℝ g z (b j) := fun j =>
    (hs.continuous_fderiv (by simp)).clm_apply continuous_const
  rw [hexp, coeff_finset_sum μ b Finset.univ
    (fun j z => ((b.repr c j : ℝ) : ℂ) * fderiv ℝ g z (b j))
    (fun j _ => (isPeriodic_fderiv_apply hp (b j)).comp _)
    (fun j _ => continuous_const.mul (hcont j))]
  simp_rw [coeff_const_mul, hj, freq_apply]
  push_cast
  rw [Finset.mul_sum, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Moments of Fourier coefficients**: for a smooth periodic `g`, the sequence
`‖n‖^k ‖ĝ(n)‖` is summable for every `k`. -/
theorem summable_pow_mul_norm_coeff (b : Basis J ℝ E) {g : E → ℂ} (hp : IsPeriodic b g)
    (hs : ContDiff ℝ ∞ g) (k : ℕ) :
    Summable fun n => ‖n‖ ^ k * ‖coeff μ b g n‖ := by
  set f := torusLift b g
  have hf : IsSmoothFiniteTorusFunction f := isSmooth_torusLift b hp hs
  have h0 := summable_norm_torusFourierCoeff μ hf
  have hj : ∀ j, Summable fun n : J → ℤ => |(n j : ℝ)| ^ k * ‖torusFourierCoeff μ f n‖ := by
    intro j
    have := summable_norm_torusFourierCoeff μ
      (isSmoothFiniteTorusFunction_iterate_torusPartialDeriv hf j k)
    refine this.congr fun n => ?_
    rw [torusFourierCoeff_iterate_torusPartialDeriv μ hf j n k, norm_mul, norm_pow, norm_neg,
      norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast]
  have hsum : Summable fun n : J → ℤ =>
      2 ^ k * (‖torusFourierCoeff μ f n‖ +
        ∑ j, |(n j : ℝ)| ^ k * ‖torusFourierCoeff μ f n‖) :=
    (h0.add (summable_sum fun j _ => hj j)).mul_left _
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hsum
  have h1 : ‖n‖ ^ k ≤ (1 + ‖n‖) ^ k :=
    pow_le_pow_left₀ (norm_nonneg _) (by linarith) k
  have h2 := one_add_norm_pow_le n k
  have hc : 0 ≤ ‖torusFourierCoeff μ f n‖ := norm_nonneg _
  calc ‖n‖ ^ k * ‖coeff μ b g n‖ ≤ 2 ^ k * (1 + ∑ j, |(n j : ℝ)| ^ k) *
        ‖torusFourierCoeff μ f n‖ := mul_le_mul_of_nonneg_right (h1.trans h2) hc
    _ = _ := by rw [mul_assoc, add_mul, one_mul, Finset.sum_mul]

end Coefficients

section Synthesis

/-- The angle coordinates as a continuous linear map. -/
def angleCoordsCLM [FiniteDimensional ℝ E] (b : Basis J ℝ E) : E →L[ℝ] (J → ℝ) :=
  LinearMap.toContinuousLinearMap ((2 * Real.pi) • b.equivFun.toLinearMap)

theorem angleCoordsCLM_apply [FiniteDimensional ℝ E] (b : Basis J ℝ E) (z : E) :
    angleCoordsCLM b z = angleCoords b z := by
  funext j
  simp [angleCoordsCLM, angleCoords]

/-- **Fourier synthesis**: `z ↦ ∑ₘ c(m) e^{2π i ⟨m, z⟩}`, defined through the Library's
torus synthesis for the counting measure on `J → ℤ`. -/
def synth (b : Basis J ℝ E) (c : (J → ℤ) → ℂ) (z : E) : ℂ :=
  torusSynthesis Measure.count id c (finiteTorusExp (angleCoords b z))

/-- The moment condition `∀ k, ∑ₙ ‖n‖^k ‖c(n)‖ < ∞`. -/
def RapidDecay (c : (J → ℤ) → ℂ) : Prop :=
  ∀ k : ℕ, Summable fun n => ‖n‖ ^ k * ‖c n‖

theorem RapidDecay.hasTorusMoments {c : (J → ℤ) → ℂ} (hc : RapidDecay c) :
    HasTorusMoments Measure.count id c := by
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, fun k => ?_⟩
  rw [integrable_count_iff]
  refine (hc k).congr fun n => ?_
  simp [norm_mul]

theorem contDiff_synth [FiniteDimensional ℝ E] (b : Basis J ℝ E) {c : (J → ℤ) → ℂ}
    (hc : RapidDecay c) : ContDiff ℝ ∞ (synth b c) := by
  have h : ContDiff ℝ ∞ (torusSynthesis Measure.count id c ∘ finiteTorusExp) :=
    contDiff_infty.mpr fun k => contDiff_torusSynthesis_comp measurable_id k hc.hasTorusMoments
  have : synth b c = (torusSynthesis Measure.count id c ∘ finiteTorusExp) ∘ angleCoordsCLM b := by
    funext z
    simp [synth, angleCoordsCLM_apply]
  rw [this]
  exact h.comp (angleCoordsCLM b).contDiff

theorem finiteTorusExp_angleCoords_add_lattice (b : Basis J ℝ E) (z : E) (m : J → ℤ) :
    finiteTorusExp (angleCoords b (z + latticePoint b m)) = finiteTorusExp (angleCoords b z) := by
  classical
  funext j
  have hrepr : b.repr (latticePoint b m) j = m j := by
    simp [latticePoint, map_sum, Finsupp.single_apply]
  simp only [finiteTorusExp, angleCoords, map_add, Finsupp.add_apply, hrepr]
  rw [mul_add, Circle.exp_eq_exp]
  exact ⟨m j, by ring⟩

theorem isPeriodic_synth (b : Basis J ℝ E) (c : (J → ℤ) → ℂ) : IsPeriodic b (synth b c) := by
  intro m z
  simp only [synth, finiteTorusExp_angleCoords_add_lattice]

theorem angleCoords_angleMap (b : Basis J ℝ E) (x : J → ℝ) : angleCoords b (angleMap b x) = x := by
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  funext j
  simp only [angleCoords, angleMap_apply, map_smul, map_sum, Finsupp.smul_apply,
    Finset.sum_apply, Basis.repr_self, Finsupp.coe_finsetSum, smul_eq_mul]
  classical
  rw [Finset.sum_eq_single j]
  · simp only [Finsupp.single_eq_same, mul_one]
    field_simp
  · intro i _ hij
    simp [hij]
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem torusLift_synth (b : Basis J ℝ E) (c : (J → ℤ) → ℂ) :
    torusLift b (synth b c) = torusSynthesis Measure.count id c := by
  funext w
  obtain ⟨x, rfl⟩ := (isOpenQuotientMap_finiteTorusExp J).surjective w
  rw [torusLift_finiteTorusExp b (isPeriodic_synth b c), synth, angleCoords_angleMap]

theorem torusSynthesis_count_eq_tsum {c : (J → ℤ) → ℂ} (hc : RapidDecay c) (w : J → Circle) :
    torusSynthesis Measure.count id c w = ∑' m, c (-m) * conj (torusCharacter m w) := by
  have hint : Integrable (fun m : J → ℤ => c m * torusCharacter m w) Measure.count := by
    rw [integrable_count_iff]
    refine (by simpa using hc 0 : Summable fun n => ‖c n‖).congr fun n => ?_
    simp [norm_torusCharacter]
  unfold torusSynthesis
  simp only [id]
  rw [integral_countable hint]
  simp only [count_real_singleton, one_smul]
  rw [← (Equiv.neg (J → ℤ)).tsum_eq]
  simp [torusCharacter_neg]

variable (μ : Measure (J → Circle)) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]

/-- The Fourier coefficients of a synthesis: `coeff (synth c) n = μ(T) c(-n)`. -/
theorem coeff_synth (b : Basis J ℝ E) {c : (J → ℤ) → ℂ} (hc : RapidDecay c) (n : J → ℤ) :
    coeff μ b (synth b c) n = μ.real univ * c (-n) := by
  unfold coeff
  rw [torusLift_synth]
  have hfun : torusSynthesis Measure.count id c =
      fun w => ∑' m, c (-m) * conj (torusCharacter m w) :=
    funext (torusSynthesis_count_eq_tsum hc)
  rw [hfun]
  refine torusFourierCoeff_tsum μ ?_ n
  have h0 : Summable fun m => ‖c m‖ := by simpa using hc 0
  exact (h0.comp_injective neg_injective)

end Synthesis

end Langlands.Analysis.PeriodicFourier
