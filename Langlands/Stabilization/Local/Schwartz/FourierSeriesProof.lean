import Langlands.Stabilization.Local.Schwartz.FourierSeries
import Langlands.Stabilization.Local.SpectralMeasureProof
import Langlands.Analysis.PeriodicFourier
import Mathlib.LinearAlgebra.Dual.Basis

/-! # Fourier series on the imaginary torus: proof

A basis `b` of `V` spanning the full lattice `Λ` identifies `Λ` with `ℤⁿ` and the imaginary
torus `RealTorus Λ` with the standard torus `Fin n → Circle` (the class of `μ` goes to
`(e^{i μ(b_j)})_j`). Under this dictionary the phases become the characters `torusCharacter`,
the Haar probability measure becomes a translation invariant probability measure, and the
three clauses of `FourierSeriesStatement` follow from the Fourier analysis on the standard torus
in `Langlands.HarmonicAnalysis.TorusFourierDecay`, `TorusFourierSynthesis` and
`TorusFourierInversion`. -/

noncomputable section
open Classical MeasureTheory Complex
open scoped ContDiff Real ComplexConjugate

namespace Langlands.Stabilization.Local.Schwartz

open Spectral
open Langlands.HarmonicAnalysis.TorusFourier
open Langlands.Plancherel (IsSmoothFiniteTorusFunction finiteTorusExp
  isOpenQuotientMap_finiteTorusExp finiteTorusExp_add)
universe u

namespace TorusCoordinates

/-! ### Weighted bounds on `ℤⁿ` -/

section Weights

variable {J : Type*} [Fintype J]

/-- A sequence on `ℤ^J` bounded after multiplication by `(1 + ‖m‖)^{2|J|}` is summable. -/
theorem summable_of_bound {a : (J → ℤ) → ℝ} (ha : ∀ m, 0 ≤ a m) {B : ℝ}
    (hB : ∀ m, (1 + ‖m‖) ^ (2 * Fintype.card J) * a m ≤ B) : Summable a := by
  refine Summable.of_nonneg_of_le ha (fun m => ?_) (summable_prod_one_add_abs_sq_inv.mul_left B)
  have hpos : 0 < (1 + ‖m‖) ^ (2 * Fintype.card J) := by positivity
  have hprodpos : 0 < ∏ j, (1 + |(m j : ℝ)|) ^ 2 := Finset.prod_pos fun j _ => by positivity
  have hprod : ∏ j, (1 + |(m j : ℝ)|) ^ 2 ≤ (1 + ‖m‖) ^ (2 * Fintype.card J) := by
    have hk : (1 + ‖m‖) ^ (2 * Fintype.card J) = ∏ _j : J, (1 + ‖m‖) ^ 2 := by
      rw [Finset.prod_const, Finset.card_univ, ← pow_mul]
    rw [hk]
    refine Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => ?_
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have h := norm_le_pi_norm m j
    rw [Int.norm_eq_abs] at h
    linarith
  have hB0 : 0 ≤ B := (mul_nonneg hpos.le (ha m)).trans (hB m)
  calc a m = (1 + ‖m‖) ^ (2 * Fintype.card J) * a m / (1 + ‖m‖) ^ (2 * Fintype.card J) := by
        field_simp
    _ ≤ B / (1 + ‖m‖) ^ (2 * Fintype.card J) := div_le_div_of_nonneg_right (hB m) hpos.le
    _ ≤ B / ∏ j, (1 + |(m j : ℝ)|) ^ 2 := div_le_div_of_nonneg_left hB0 hprodpos hprod
    _ = B * ∏ j, ((1 + |(m j : ℝ)|) ^ 2)⁻¹ := by
        rw [div_eq_mul_inv, Finset.prod_inv_distrib]

/-- Bounds on `‖c m‖` and on `|m_j|^N ‖c m‖` for every coordinate give bounds on
`(1 + ‖m‖)^K ‖c m‖`. -/
theorem exists_weighted_bound {c : (J → ℤ) → ℂ} (h0 : ∃ C, ∀ m, ‖c m‖ ≤ C)
    (hj : ∀ (j : J) (N : ℕ), ∃ C, ∀ m, |(m j : ℝ)| ^ N * ‖c m‖ ≤ C) (K : ℕ) :
    ∃ B, ∀ m, (1 + ‖m‖) ^ K * ‖c m‖ ≤ B := by
  obtain ⟨C0, hC0⟩ := h0
  choose C hC using fun j => hj j K
  refine ⟨2 ^ K * (C0 + ∑ j, C j), fun m => ?_⟩
  calc (1 + ‖m‖) ^ K * ‖c m‖ ≤ 2 ^ K * (1 + ∑ j, |(m j : ℝ)| ^ K) * ‖c m‖ :=
        mul_le_mul_of_nonneg_right (one_add_norm_pow_le m K) (norm_nonneg _)
    _ = 2 ^ K * (‖c m‖ + ∑ j, |(m j : ℝ)| ^ K * ‖c m‖) := by
        rw [mul_assoc, add_mul, one_mul, Finset.sum_mul]
    _ ≤ 2 ^ K * (C0 + ∑ j, C j) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (hC0 m) (Finset.sum_le_sum fun j _ => hC j m)) (by positivity)

/-- Weighted bounds of every order give the moment condition `RapidDecay`. -/
theorem rapidDecay_of_bound {c : (J → ℤ) → ℂ}
    (h : ∀ K : ℕ, ∃ B, ∀ m, (1 + ‖m‖) ^ K * ‖c m‖ ≤ B) :
    Langlands.Analysis.PeriodicFourier.RapidDecay c := by
  intro k
  obtain ⟨B, hB⟩ := h (2 * Fintype.card J + k)
  refine summable_of_bound (fun m => by positivity) (B := B) fun m => ?_
  have hm : ‖m‖ ≤ 1 + ‖m‖ := by linarith
  calc (1 + ‖m‖) ^ (2 * Fintype.card J) * (‖m‖ ^ k * ‖c m‖)
      ≤ (1 + ‖m‖) ^ (2 * Fintype.card J) * ((1 + ‖m‖) ^ k * ‖c m‖) := by
        gcongr
    _ = (1 + ‖m‖) ^ (2 * Fintype.card J + k) * ‖c m‖ := by rw [pow_add]; ring
    _ ≤ B := hB m

variable [DecidableEq J]

/-- The Fourier coefficients of a smooth function on the standard torus decay faster than
every power of `1 + ‖m‖`. -/
theorem exists_coeff_bound (μ : Measure (J → Circle)) [IsFiniteMeasure μ]
    [μ.IsMulLeftInvariant] {f : (J → Circle) → ℂ} (hf : IsSmoothFiniteTorusFunction f)
    (K : ℕ) : ∃ B, ∀ m, (1 + ‖m‖) ^ K * ‖torusFourierCoeff μ f m‖ ≤ B := by
  obtain ⟨M₀, hM₀⟩ := exists_norm_le_of_isSmooth hf
  choose Mj hMj using fun j =>
    exists_norm_le_of_isSmooth (isSmoothFiniteTorusFunction_iterate_torusPartialDeriv hf j K)
  set M := |M₀| + ∑ j, |Mj j|
  have hsumj : ∀ j, |Mj j| ≤ ∑ i, |Mj i| := fun j =>
    Finset.single_le_sum (f := fun i => |Mj i|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)
  have hM0 : ∀ z, ‖f z‖ ≤ M := fun z =>
    (hM₀ z).trans ((le_abs_self _).trans (le_add_of_nonneg_right
      (Finset.sum_nonneg fun i _ => abs_nonneg _)))
  have hM : ∀ j z, ‖(torusPartialDeriv j)^[K] f z‖ ≤ M := fun j z =>
    (hMj j z).trans ((le_abs_self _).trans ((hsumj j).trans
      (le_add_of_nonneg_left (abs_nonneg _))))
  exact ⟨_, one_add_norm_pow_mul_norm_torusFourierCoeff_le μ hf K hM0 hM⟩

end Weights

/-- A Fourier synthesis for the counting measure on `ℤ^J` is the corresponding series. -/
theorem torusSynthesis_count_eq {J : Type*} [Fintype J] {c : (J → ℤ) → ℂ}
    (hc : Summable fun m => ‖c m‖) (w : J → Circle) :
    torusSynthesis Measure.count id c w = ∑' m, torusCharacter m w * c m := by
  have hint : Integrable (fun m : J → ℤ => c m * torusCharacter m w) Measure.count := by
    rw [integrable_count_iff]
    exact hc.congr fun m => by rw [norm_mul, norm_torusCharacter, mul_one]
  unfold torusSynthesis
  simp only [id]
  rw [integral_countable hint]
  simp only [count_real_singleton, one_smul, mul_comm]

/-! ### The lattice and the torus in coordinates -/

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V} {n : ℕ}
  (b : Module.Basis (Fin n) ℝ V)

/-- The vector `∑ᵢ mᵢ bᵢ` with integer coordinates `m`. -/
def latticeVec (m : Fin n → ℤ) : V := ∑ i, (m i : ℝ) • b i

theorem repr_latticeVec (m : Fin n → ℤ) (i : Fin n) : b.repr (latticeVec b m) i = m i := by
  rw [latticeVec, b.repr_sum_self]

theorem apply_latticeVec (l : V →ₗ[ℝ] ℝ) (m : Fin n → ℤ) :
    l (latticeVec b m) = ∑ i, (m i : ℝ) * l (b i) := by
  simp [latticeVec, map_sum, map_smul, smul_eq_mul]

/-- The linear form with value `x j` on `b j`. -/
def dualVec (x : Fin n → ℝ) : V →ₗ[ℝ] ℝ := ∑ j, x j • b.coord j

theorem dualVec_apply_basis (x : Fin n → ℝ) (j : Fin n) : dualVec b x (b j) = x j := by
  simp [dualVec, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

theorem dualVec_basis_apply (μ : V →ₗ[ℝ] ℝ) : dualVec b (fun j => μ (b j)) = μ :=
  b.sum_dual_apply_smul_coord μ

theorem continuous_eval (x : V) : Continuous fun l : V →ₗ[ℝ] ℝ => l x :=
  (continuous_apply x).comp (show Continuous (dualValues (V := V)) from continuous_induced_dom)

theorem dualVec_apply (x : Fin n → ℝ) (v : V) : dualVec b x v = ∑ j, x j * b.coord j v := by
  simp only [dualVec, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

theorem continuous_dualVec : Continuous (dualVec b) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro v
  change Continuous fun x : Fin n → ℝ => dualVec b x v
  simp only [dualVec_apply]
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const

variable {b} (hb : (Submodule.span ℤ (Set.range b)).toAddSubgroup = Λ)
include hb

theorem mem_iff {x : V} : x ∈ Λ ↔ x ∈ Submodule.span ℤ (Set.range b) := by
  rw [← hb, Submodule.mem_toAddSubgroup]

theorem latticeVec_mem (m : Fin n → ℤ) : latticeVec b m ∈ Λ := by
  rw [mem_iff hb]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [Int.cast_smul_eq_zsmul ℝ]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem exists_latticeVec {x : V} (hx : x ∈ Λ) : ∃ m, latticeVec b m = x := by
  rw [mem_iff hb, Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨m, hm⟩ := hx
  refine ⟨m, ?_⟩
  rw [← hm, latticeVec]
  exact Finset.sum_congr rfl fun i _ => Int.cast_smul_eq_zsmul ℝ (m i) (b i)

/-- The lattice `Λ` is `ℤⁿ` through the basis `b`. -/
def latticeEquiv : (Fin n → ℤ) ≃ Λ :=
  Equiv.ofBijective (fun m => ⟨latticeVec b m, latticeVec_mem hb m⟩)
    ⟨fun m m' h => by
      funext i
      have := congrArg (fun v => b.repr v i) (congrArg Subtype.val h)
      simpa [repr_latticeVec] using this,
     fun x => by
      obtain ⟨m, hm⟩ := exists_latticeVec hb x.2
      exact ⟨m, Subtype.ext hm⟩⟩

@[simp] theorem latticeEquiv_coe (m : Fin n → ℤ) :
    ((latticeEquiv hb m : Λ) : V) = latticeVec b m := rfl

theorem latticeEquiv_neg (m : Fin n → ℤ) : latticeEquiv hb (-m) = -latticeEquiv hb m := by
  apply Subtype.ext
  simp [latticeVec, Finset.sum_neg_distrib, neg_smul]

theorem mem_periods_iff (μ : V →ₗ[ℝ] ℝ) :
    μ ∈ periods Λ ↔ ∀ j, ∃ k : ℤ, μ (b j) = k * (2 * π) := by
  constructor
  · intro h j
    have hj : b j ∈ Λ := (mem_iff hb).mpr (Submodule.subset_span ⟨j, rfl⟩)
    exact h ⟨b j, hj⟩
  · intro h x
    obtain ⟨m, hm⟩ := exists_latticeVec hb x.2
    choose k hk using h
    refine ⟨∑ i, m i * k i, ?_⟩
    rw [← hm, apply_latticeVec]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hk i]
    ring

omit hb in
/-- The coordinates `(e^{i μ(b_j)})_j` of a point of the imaginary torus. -/
def toCircle (b : Module.Basis (Fin n) ℝ V) (t : RealTorus Λ) : Fin n → Circle :=
  finiteTorusExp fun j => t.out (b j)

omit hb in
/-- The inverse coordinates: the class of the form with value `arg w_j` on `b j`. -/
def fromCircle (b : Module.Basis (Fin n) ℝ V) (w : Fin n → Circle) : RealTorus Λ :=
  QuotientAddGroup.mk (dualVec b fun j => arg (w j))

theorem toCircle_mk (μ : V →ₗ[ℝ] ℝ) :
    toCircle b (QuotientAddGroup.mk μ : RealTorus Λ) = finiteTorusExp fun j => μ (b j) := by
  have he : (QuotientAddGroup.mk (QuotientAddGroup.mk μ : RealTorus Λ).out : RealTorus Λ) =
      QuotientAddGroup.mk μ := Quotient.out_eq _
  have hp := (mem_periods_iff hb _).mp (QuotientAddGroup.eq_iff_sub_mem.mp he)
  funext j
  obtain ⟨k, hk⟩ := hp j
  rw [LinearMap.sub_apply] at hk
  exact Circle.exp_eq_exp.mpr ⟨k, by linarith⟩

theorem fromCircle_finiteTorusExp (x : Fin n → ℝ) :
    (fromCircle b (finiteTorusExp x) : RealTorus Λ) = QuotientAddGroup.mk (dualVec b x) := by
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  rw [mem_periods_iff hb]
  intro j
  obtain ⟨m, hm⟩ : ∃ m : ℤ, arg ((finiteTorusExp x) j : ℂ) = x j + m * (2 * π) :=
    Circle.exp_eq_exp.1 (Circle.exp_arg ((finiteTorusExp x) j))
  refine ⟨m, ?_⟩
  rw [LinearMap.sub_apply, dualVec_apply_basis, dualVec_apply_basis, hm]
  ring

theorem toCircle_fromCircle (w : Fin n → Circle) :
    toCircle b (fromCircle b w : RealTorus Λ) = w := by
  rw [fromCircle, toCircle_mk hb]
  funext j
  simp only [finiteTorusExp, dualVec_apply_basis, Circle.exp_arg]

theorem fromCircle_toCircle (t : RealTorus Λ) : fromCircle b (toCircle b t) = t := by
  obtain ⟨μ, rfl⟩ := QuotientAddGroup.mk_surjective t
  rw [toCircle_mk hb, fromCircle_finiteTorusExp hb, dualVec_basis_apply]

theorem continuous_toCircle : Continuous (toCircle b : RealTorus Λ → Fin n → Circle) := by
  apply (QuotientAddGroup.isQuotientMap_mk (periods Λ)).continuous_iff.mpr
  have : toCircle b ∘ (QuotientAddGroup.mk : (V →ₗ[ℝ] ℝ) → RealTorus Λ) =
      fun μ : V →ₗ[ℝ] ℝ => finiteTorusExp fun j => μ (b j) :=
    funext (toCircle_mk hb)
  rw [this]
  exact (isOpenQuotientMap_finiteTorusExp _).continuous.comp
    (continuous_pi fun j => continuous_eval (b j))

theorem continuous_fromCircle : Continuous (fromCircle b : (Fin n → Circle) → RealTorus Λ) := by
  apply (isOpenQuotientMap_finiteTorusExp (Fin n)).isQuotientMap.continuous_iff.mpr
  have : (fromCircle b : (Fin n → Circle) → RealTorus Λ) ∘ finiteTorusExp =
      fun x => (QuotientAddGroup.mk (dualVec b x) : RealTorus Λ) :=
    funext (fromCircle_finiteTorusExp hb)
  rw [this]
  exact QuotientAddGroup.continuous_mk.comp (continuous_dualVec b)

/-- The imaginary torus is homeomorphic to the standard torus `Fin n → Circle`. -/
def torusHomeo : RealTorus Λ ≃ₜ (Fin n → Circle) where
  toFun := toCircle b
  invFun := fromCircle b
  left_inv := fromCircle_toCircle hb
  right_inv := toCircle_fromCircle hb
  continuous_toFun := continuous_toCircle hb
  continuous_invFun := continuous_fromCircle hb

@[simp] theorem torusHomeo_apply (t : RealTorus Λ) : torusHomeo hb t = toCircle b t := rfl

theorem toCircle_add (s t : RealTorus Λ) :
    toCircle b (s + t) = toCircle b s * toCircle b t := by
  obtain ⟨μ, rfl⟩ := QuotientAddGroup.mk_surjective s
  obtain ⟨ν, rfl⟩ := QuotientAddGroup.mk_surjective t
  rw [← QuotientAddGroup.mk_add, toCircle_mk hb, toCircle_mk hb, toCircle_mk hb,
    ← finiteTorusExp_add]
  rfl

/-- The phase of `∑ mᵢ bᵢ` is the character `torusCharacter m` in the coordinates. -/
theorem phase_latticeEquiv (m : Fin n → ℤ) (t : RealTorus Λ) :
    phase (latticeEquiv hb m) t = torusCharacter m (toCircle b t) := by
  obtain ⟨μ, rfl⟩ := QuotientAddGroup.mk_surjective t
  rw [phase_mk, toCircle_mk hb, torusCharacter_finiteTorusExp, angleForm_apply, latticeEquiv_coe,
    apply_latticeVec]

/-! ### The measure, coefficients, series and smoothness in coordinates -/

variable (σ : Measure (RealTorus Λ))

/-- The image of `σ` on the standard torus. -/
def circleMeasure : Measure (Fin n → Circle) := σ.map (torusHomeo hb)

theorem isProbabilityMeasure_circleMeasure [IsProbabilityMeasure σ] :
    IsProbabilityMeasure (circleMeasure hb σ) :=
  (Measure.isProbabilityMeasure_map_iff
    (torusHomeo hb).continuous.measurable.aemeasurable).2 inferInstance

theorem isMulLeftInvariant_circleMeasure [σ.IsAddLeftInvariant] :
    (circleMeasure hb σ).IsMulLeftInvariant := by
  constructor
  intro g
  have hΨ : Measurable (torusHomeo hb) := (torusHomeo hb).continuous.measurable
  have hcomp : (fun w => g * w) ∘ (torusHomeo hb) =
      (torusHomeo hb) ∘ (fun t => fromCircle b g + t) := by
    funext t
    simp only [Function.comp_apply, torusHomeo_apply]
    rw [toCircle_add hb, toCircle_fromCircle hb]
  have hL : Measurable fun w : Fin n → Circle => g * w :=
    (continuous_const.mul continuous_id).measurable
  have hT : Measurable fun t : RealTorus Λ => fromCircle b g + t := by
    have hc : Continuous fun t : RealTorus Λ => fromCircle b g + t := by fun_prop
    exact hc.measurable
  rw [circleMeasure, Measure.map_map hL hΨ, hcomp, ← Measure.map_map hΨ hT,
    map_add_left_eq_self σ (fromCircle b g)]

theorem integral_circleMeasure (f : (Fin n → Circle) → ℂ) :
    ∫ w, f w ∂(circleMeasure hb σ) = ∫ t, f (toCircle b t) ∂σ :=
  (torusHomeo hb).measurableEmbedding.integral_map f

/-- The Fourier coefficient on the imaginary torus is a Fourier coefficient on the standard
torus, at the opposite frequency. -/
theorem torusCoefficient_eq (F : RealTorus Λ → ℂ) (m : Fin n → ℤ) :
    torusCoefficient σ F (latticeEquiv hb m) =
      torusFourierCoeff (circleMeasure hb σ) (fun w => F (fromCircle b w)) (-m) := by
  rw [torusFourierCoeff, integral_circleMeasure, torusCoefficient]
  congr 1
  funext t
  rw [fromCircle_toCircle hb, ← phase_latticeEquiv hb, latticeEquiv_neg]

omit σ in
theorem series_eq (c : Λ → ℂ) (t : RealTorus Λ) :
    series c t = ∑' m, torusCharacter m (toCircle b t) * c (latticeEquiv hb m) := by
  rw [series, ← (latticeEquiv hb).tsum_eq]
  simp only [phase_latticeEquiv hb]

omit σ in
theorem isSmooth_of_torusSmooth {F : RealTorus Λ → ℂ} (hF : TorusSmooth F) :
    IsSmoothFiniteTorusFunction (fun w => F (fromCircle b w)) := by
  unfold IsSmoothFiniteTorusFunction
  have : ((fun w => F (fromCircle b w)) ∘ finiteTorusExp) =
      fun s : Fin n → ℝ => F (QuotientAddGroup.mk (∑ i, s i • b.coord i)) := by
    funext s
    simp only [Function.comp_apply, fromCircle_finiteTorusExp hb, dualVec]
  rw [this]
  exact hF n fun i => b.coord i

omit σ in
theorem torusSmooth_of_isSmooth {f : (Fin n → Circle) → ℂ} (hf : IsSmoothFiniteTorusFunction f) :
    TorusSmooth (fun t : RealTorus Λ => f (toCircle b t)) := by
  intro m e
  have hA : ContDiff ℝ ∞ (fun s : Fin m → ℝ => fun j : Fin n => ∑ i, s i * e i (b j)) :=
    contDiff_pi.2 fun j => ContDiff.sum fun i _ =>
      (contDiff_apply ℝ (fun _ : Fin m => ℝ) i).mul contDiff_const
  have : (fun s : Fin m → ℝ =>
      f (toCircle b (QuotientAddGroup.mk (∑ i, s i • e i) : RealTorus Λ))) =
      (f ∘ finiteTorusExp) ∘ (fun s : Fin m → ℝ => fun j : Fin n => ∑ i, s i * e i (b j)) := by
    funext s
    simp only [Function.comp_apply, toCircle_mk hb, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul]
  rw [this]
  exact hf.comp hA

omit σ in
theorem bound_of_rapidlyDecreasing {c : Λ → ℂ} (hc : RapidlyDecreasing c) (K : ℕ) :
    ∃ B, ∀ m, (1 + ‖m‖) ^ K * ‖c (latticeEquiv hb m)‖ ≤ B := by
  refine exists_weighted_bound ?_ ?_ K
  · obtain ⟨C, hC⟩ := hc 0 0
    exact ⟨C, fun m => by simpa using hC (latticeEquiv hb m)⟩
  · intro j N
    obtain ⟨C, hC⟩ := hc (b.coord j) N
    refine ⟨C, fun m => ?_⟩
    have := hC (latticeEquiv hb m)
    rwa [latticeEquiv_coe, Module.Basis.coord_apply, repr_latticeVec] at this

omit σ in
theorem rapidlyDecreasing_of_bound {c : Λ → ℂ}
    (h : ∀ K : ℕ, ∃ B, ∀ m, (1 + ‖m‖) ^ K * ‖c (latticeEquiv hb m)‖ ≤ B) :
    RapidlyDecreasing c := by
  intro l N
  obtain ⟨B, hB⟩ := h N
  set A := ∑ j, |l (b j)|
  refine ⟨A ^ N * B, fun x => ?_⟩
  obtain ⟨m, rfl⟩ := (latticeEquiv hb).surjective x
  have hl : |l (latticeEquiv hb m)| ≤ A * (1 + ‖m‖) := by
    rw [latticeEquiv_coe, apply_latticeVec]
    calc |∑ i, (m i : ℝ) * l (b i)| ≤ ∑ i, |(m i : ℝ) * l (b i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, (1 + ‖m‖) * |l (b i)| := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have h := norm_le_pi_norm m i
          rw [Int.norm_eq_abs] at h
          linarith
      _ = A * (1 + ‖m‖) := by rw [← Finset.mul_sum]; ring
  have hA : 0 ≤ A := Finset.sum_nonneg fun j _ => abs_nonneg _
  calc |l (latticeEquiv hb m)| ^ N * ‖c (latticeEquiv hb m)‖
      ≤ (A * (1 + ‖m‖)) ^ N * ‖c (latticeEquiv hb m)‖ := by gcongr
    _ = A ^ N * ((1 + ‖m‖) ^ N * ‖c (latticeEquiv hb m)‖) := by rw [mul_pow]; ring
    _ ≤ A ^ N * B := by gcongr; exact hB m

/-! ### The three clauses -/

/-- Fourier synthesis from rapidly decreasing coefficients. -/
theorem synthesis [σ.IsAddLeftInvariant] [IsProbabilityMeasure σ] {c : Λ → ℂ}
    (hc : RapidlyDecreasing c) :
    (∀ t, Summable fun x => phase x t * c x) ∧ TorusSmooth (series c) ∧
      torusCoefficient σ (series c) = c := by
  have := isProbabilityMeasure_circleMeasure hb σ
  have := isMulLeftInvariant_circleMeasure hb σ
  set c' : (Fin n → ℤ) → ℂ := fun m => c (latticeEquiv hb m) with hc'def
  have hc' : Langlands.Analysis.PeriodicFourier.RapidDecay c' :=
    rapidDecay_of_bound (bound_of_rapidlyDecreasing hb hc)
  have hs : Summable fun m => ‖c' m‖ := by simpa using hc' 0
  set f : (Fin n → Circle) → ℂ := fun w => ∑' m, torusCharacter m w * c' m with hfdef
  have hseries : ∀ t, series c t = f (toCircle b t) := series_eq hb c
  refine ⟨fun t => ?_, ?_, ?_⟩
  · rw [← (latticeEquiv hb).summable_iff]
    refine Summable.of_norm_bounded hs fun m => ?_
    simp only [Function.comp_apply, norm_mul, phase, norm_exp_ofReal_mul_I, one_mul, le_refl, c']
  · have hf : IsSmoothFiniteTorusFunction f := by
      have := isSmoothFiniteTorusFunction_torusSynthesis measurable_id hc'.hasTorusMoments
      convert this using 1
      funext w
      exact (torusSynthesis_count_eq hs w).symm
    have := torusSmooth_of_isSmooth hb hf
    convert this using 1
    funext t
    exact hseries t
  · funext x
    obtain ⟨m, rfl⟩ := (latticeEquiv hb).surjective x
    rw [torusCoefficient_eq hb σ]
    have hfun : (fun w => series c (fromCircle b w)) =
        fun w => ∑' k, c' (-k) * conj (torusCharacter k w) := by
      funext w
      rw [hseries, toCircle_fromCircle hb]
      show ∑' m, torusCharacter m w * c' m = _
      rw [← (Equiv.neg (Fin n → ℤ)).tsum_eq (fun k => c' (-k) * conj (torusCharacter k w))]
      refine tsum_congr fun m => ?_
      simp [torusCharacter_neg, mul_comm]
    rw [hfun, torusFourierCoeff_tsum _ (hs.comp_injective neg_injective)]
    simp [c']

/-- Fourier analysis of smooth functions on the imaginary torus. -/
theorem analysis [σ.IsAddLeftInvariant] [IsProbabilityMeasure σ] {F : RealTorus Λ → ℂ}
    (hF : TorusSmooth F) :
    RapidlyDecreasing (torusCoefficient σ F) ∧ series (torusCoefficient σ F) = F := by
  have := isProbabilityMeasure_circleMeasure hb σ
  have := isMulLeftInvariant_circleMeasure hb σ
  set f : (Fin n → Circle) → ℂ := fun w => F (fromCircle b w) with hfdef
  have hf : IsSmoothFiniteTorusFunction f := isSmooth_of_torusSmooth hb hF
  have hcoef := torusCoefficient_eq hb σ F
  refine ⟨rapidlyDecreasing_of_bound hb fun K => ?_, ?_⟩
  · obtain ⟨B, hB⟩ := exists_coeff_bound (circleMeasure hb σ) hf K
    exact ⟨B, fun m => by simpa [hcoef, norm_neg] using hB (-m)⟩
  · funext t
    rw [series_eq hb]
    simp only [hcoef]
    have h := hasSum_torusFourierCoeff_mul_conj_of_isSmooth (circleMeasure hb σ) hf (toCircle b t)
    rw [← (Equiv.neg (Fin n → ℤ)).hasSum_iff] at h
    have h' : HasSum (fun m => torusCharacter m (toCircle b t) *
        torusFourierCoeff (circleMeasure hb σ) f (-m)) (F t) := by
      convert h using 1
      · funext m
        simp [torusCharacter_neg, mul_comm]
      · simp [f, fromCircle_toCircle hb]
    exact h'.tsum_eq

omit hb in
theorem monomial_contour (ν : V →ₗ[ℝ] ℝ) (t : RealTorus Λ) (x : Λ) :
    monomial x (contour ν t) = exp ((ν x : ℝ) : ℂ) * phase x t := by
  rw [phase, ← Complex.exp_add]
  simp only [monomial, contour, point]
  congr 1
  simp [Complex.ofRealAm]
  ring

omit hb in
theorem shifted_eq (ν : V →ₗ[ℝ] ℝ) (F : Torus Λ → ℂ) (x : Λ) :
    shifted σ ν F x =
      exp (-((ν x : ℝ) : ℂ)) * torusCoefficient σ (fun t => F (contour ν t)) x := by
  rw [shifted, torusCoefficient, ← integral_const_mul]
  congr 1
  funext t
  rw [monomial_contour]
  simp only [AddSubgroup.coe_neg, map_neg, ofReal_neg]
  ring

omit hb σ in
/-- A regular function restricted to a contour is smooth along every finite family of
linear forms. -/
theorem contDiff_regular_contour (ν : V →ₗ[ℝ] ℝ) {r : Torus Λ → ℂ} (hr : r ∈ regular Λ)
    {m : ℕ} (e : Fin m → (V →ₗ[ℝ] ℝ)) :
    ContDiff ℝ ∞ fun s : Fin m → ℝ =>
      r (contour ν (QuotientAddGroup.mk (∑ i, s i • e i) : RealTorus Λ)) := by
  induction hr using Algebra.adjoin_induction with
  | mem r hr =>
    obtain ⟨x, rfl⟩ := hr
    have : (fun s : Fin m → ℝ =>
        (contour ν (QuotientAddGroup.mk (∑ i, s i • e i) : RealTorus Λ)).val x) =
        fun s => exp ((ν x : ℝ) : ℂ) * exp (((∑ i, s i * e i x : ℝ) : ℂ) * I) := by
      funext s
      change monomial x _ = _
      rw [monomial_contour, phase_mk]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [this]
    have h0 : ContDiff ℝ ∞ fun s : Fin m → ℝ => ∑ i, s i * e i x :=
      ContDiff.sum fun i _ => (contDiff_apply ℝ (fun _ : Fin m => ℝ) i).mul contDiff_const
    have h1 : ContDiff ℝ ∞ fun s : Fin m → ℝ => ((∑ i, s i * e i x : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp h0
    exact contDiff_const.mul (h1.mul contDiff_const).cexp
  | algebraMap c =>
    simp only [Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    exact contDiff_const
  | add r₁ r₂ _ _ h₁ h₂ => exact h₁.add h₂
  | mul r₁ r₂ _ _ h₁ h₂ => exact h₁.mul h₂

omit hb σ in
/-- A function on the complex torus that is a quotient of regular functions without poles on
the contour is smooth on that contour. -/
theorem torusSmooth_contour {F d g : Torus Λ → ℂ} (hd : d ∈ regular Λ) (hg : g ∈ regular Λ)
    (hFdg : ∀ z, d z ≠ 0 → F z * d z = g z) {ν : V →ₗ[ℝ] ℝ} (hν : ∀ t, d (contour ν t) ≠ 0) :
    TorusSmooth (fun t : RealTorus Λ => F (contour ν t)) := by
  intro m e
  have heq : (fun s : Fin m → ℝ => F (contour ν (QuotientAddGroup.mk (∑ i, s i • e i)))) =
      fun s => g (contour ν (QuotientAddGroup.mk (∑ i, s i • e i) : RealTorus Λ)) *
        (d (contour ν (QuotientAddGroup.mk (∑ i, s i • e i) : RealTorus Λ)))⁻¹ := by
    funext s
    rw [← hFdg _ (hν _), mul_inv_cancel_right₀ (hν _)]
  rw [heq]
  exact (contDiff_regular_contour ν hg e).mul
    ((contDiff_regular_contour ν hd e).inv fun s => hν _)

/-- Inversion on a shifted contour that avoids the zeros of a clearing denominator. -/
theorem contour_inversion [σ.IsAddLeftInvariant] [IsProbabilityMeasure σ]
    {F d g : Torus Λ → ℂ} (hd : d ∈ regular Λ) (hg : g ∈ regular Λ)
    (hFdg : ∀ z, d z ≠ 0 → F z * d z = g z) {ν : V →ₗ[ℝ] ℝ}
    (hν : ∀ t, d (contour ν t) ≠ 0) (t : RealTorus Λ) :
    Summable (fun x => monomial x (contour ν t) * shifted σ ν F x) ∧
      ∑' x, monomial x (contour ν t) * shifted σ ν F x = F (contour ν t) := by
  have hh := torusSmooth_contour hd hg hFdg hν
  obtain ⟨hdec, hser⟩ := analysis hb σ hh
  obtain ⟨hsum, -, -⟩ := synthesis hb σ hdec
  have key : ∀ x, monomial x (contour ν t) * shifted σ ν F x =
      phase x t * torusCoefficient σ (fun t => F (contour ν t)) x := by
    intro x
    rw [monomial_contour, shifted_eq, Complex.exp_neg]
    have := exp_ne_zero ((ν x : ℝ) : ℂ)
    field_simp
  simp_rw [key]
  exact ⟨hsum t, congrFun hser t⟩

end TorusCoordinates

open TorusCoordinates in
/-- Fourier synthesis, Fourier analysis and shifted-contour inversion on the imaginary torus
of a full lattice. -/
theorem fourierSeries : FourierSeriesStatement.{u} := by
  intro V _ _ Λ hΛ σ _ _
  obtain ⟨n, b, hb⟩ := hΛ
  exact ⟨fun c hc => synthesis hb σ hc, fun F hF => analysis hb σ hF,
    fun F d g hd hg hFdg ν hν t => contour_inversion hb σ hd hg hFdg hν t⟩

end Langlands.Stabilization.Local.Schwartz
