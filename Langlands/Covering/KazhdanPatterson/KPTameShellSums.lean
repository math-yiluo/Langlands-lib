import Langlands.Covering.KazhdanPatterson.KPTameShellIntegrals
import Langlands.BaseChange.WeylHaarScaling

/-! # Sums of shell integrals over the elements of bounded order -/

noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal

namespace Langlands.KazhdanPatterson

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The elements of order at most `N` (all nonzero). -/
def ordAtMost (N : ℤ) : Set F := {t | FML.ord F t ≤ ((N : ℤ) : WithTop ℤ)}

theorem measurableSet_ordAtMost [MeasurableSpace F] [BorelSpace F] (N : ℤ) :
    MeasurableSet (ordAtMost N : Set F) := by
  have h : (ordAtMost N : Set F) = (FML.lattice F (N + 1) : Set F)ᶜ := by
    ext t
    simp only [ordAtMost, Set.mem_ofPred_eq, Set.mem_compl_iff, SetLike.mem_coe, FML.mem_lattice]
    generalize FML.ord F t = o
    induction o using WithTop.recTopCoe with
    | top => simp
    | coe m =>
      rw [WithTop.coe_le_coe, WithTop.coe_le_coe]
      omega
  rw [h]
  exact (isOpen_lattice (N + 1)).measurableSet.compl

/-- Multiplication by an element of order `e` moves the shell of order `k` to the shell of order
`e + k`. -/
theorem mul_mem_ordShell_iff {a : F} {e : ℤ} (ha : FML.ord F a = ((e : ℤ) : WithTop ℤ)) (k : ℤ)
    (t : F) : a * t ∈ ordShell (e + k) ↔ t ∈ ordShell k := by
  change FML.ord F (a * t) = _ ↔ FML.ord F t = _
  rw [FML.ord_mul, ha]
  generalize FML.ord F t = o
  induction o using WithTop.recTopCoe with
  | top =>
    rw [WithTop.add_top]
    exact iff_of_false WithTop.top_ne_coe WithTop.top_ne_coe
  | coe m =>
    rw [← WithTop.coe_add, WithTop.coe_inj, WithTop.coe_inj]
    constructor <;> intro h <;> omega

section Scaling

variable [MeasurableSpace F] [BorelSpace F]

/-- Change of variables `t ↦ a t` in a set integral for an additive Haar measure:
`∫_s g = |a| ∫_{a⁻¹ s} g(a t) dt`. -/
theorem setIntegral_eq_mul_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μF : Measure F) [μF.IsAddHaarMeasure] {a : F} (ha : a ≠ 0) (s : Set F) (g : F → E) :
    ∫ t in s, g t ∂μF =
      (BaseChange.residueAbsoluteNNReal F a : ℝ) • ∫ t in (fun t => a * t) ⁻¹' s, g (a * t) ∂μF := by
  have he : MeasurableEmbedding (fun t : F => a * t) :=
    (Homeomorph.mulLeft₀ a ha).measurableEmbedding
  have h := he.setIntegral_map (μ := μF) g s
  rw [BaseChange.map_mul_residueAbsolute F μF a ha, Measure.restrict_smul,
    integral_smul_nnreal_measure] at h
  have hc : (BaseChange.residueAbsoluteNNReal F a : ℝ) ≠ 0 := by
    have : BaseChange.residueAbsoluteNNReal F a ≠ 0 := by
      intro h0
      have h1 := BaseChange.map_mul_residueAbsolute F μF a ha
      rw [h0, inv_zero, zero_smul] at h1
      have h2 : (μF.map fun y => a * y) Set.univ = 0 := by rw [h1]; rfl
      rw [Measure.map_apply he.measurable MeasurableSet.univ, Set.preimage_univ] at h2
      exact (Measure.measure_univ_pos.mpr (NeZero.ne μF)).ne' h2
    exact_mod_cast this
  rw [← h, NNReal.smul_def, smul_smul, NNReal.coe_inv, mul_inv_cancel₀ hc, one_smul]

/-- If `f(a t) = c f(t)` on the shell of order `k`, where `a` has order `e`, then the integral of
`f` over the shell of order `e + k` is `|a| c` times its integral over the shell of order `k`. -/
theorem setIntegral_ordShell_mul_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μF : Measure F) [μF.IsAddHaarMeasure] {a : F} (ha : a ≠ 0) {e : ℤ}
    (hae : FML.ord F a = ((e : ℤ) : WithTop ℤ)) (k : ℤ) (f : F → E) (c : ℝ)
    (hf : ∀ t ∈ ordShell k, f (a * t) = c • f t) :
    ∫ t in ordShell (e + k), f t ∂μF =
      ((BaseChange.residueAbsoluteNNReal F a : ℝ) * c) • ∫ t in ordShell k, f t ∂μF := by
  rw [setIntegral_eq_mul_left μF ha]
  have hpre : (fun t => a * t) ⁻¹' (ordShell (e + k) : Set F) = ordShell k := by
    ext t
    exact mul_mem_ordShell_iff hae k t
  rw [hpre, setIntegral_congr_fun (measurableSet_ordShell k) hf, integral_smul, smul_smul]

/-- The complex-scalar form of `setIntegral_ordShell_mul_left`. -/
theorem setIntegral_ordShell_mul_left_complex (μF : Measure F) [μF.IsAddHaarMeasure] {a : F}
    (ha : a ≠ 0) {e : ℤ} (hae : FML.ord F a = ((e : ℤ) : WithTop ℤ)) (k : ℤ) (f : F → ℂ)
    (c : ℂ) (hf : ∀ t ∈ ordShell k, f (a * t) = c * f t) :
    ∫ t in ordShell (e + k), f t ∂μF =
      (((BaseChange.residueAbsoluteNNReal F a : ℝ) : ℂ) * c) * ∫ t in ordShell k, f t ∂μF := by
  rw [setIntegral_eq_mul_left μF ha]
  have hpre : (fun t => a * t) ⁻¹' (ordShell (e + k) : Set F) = ordShell k := by
    ext t
    exact mul_mem_ordShell_iff hae k t
  rw [hpre, setIntegral_congr_fun (measurableSet_ordShell k) hf, integral_const_mul,
    Complex.real_smul, mul_assoc]

end Scaling

/-- The order `-(j + m n)`, indexing the shells of nonpositive order by `(j, m) : Fin n × ℕ`. -/
def shellIndex (n : ℕ) (p : Fin n × ℕ) : ℤ := -(((p.1 : ℕ) : ℤ) + (p.2 : ℤ) * (n : ℤ))

theorem shellIndex_nonpos (n : ℕ) (p : Fin n × ℕ) : shellIndex n p ≤ 0 := by
  unfold shellIndex
  have h1 : (0 : ℤ) ≤ ((p.1 : ℕ) : ℤ) := Int.natCast_nonneg _
  have h2 : (0 : ℤ) ≤ (p.2 : ℤ) * (n : ℤ) := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  omega

theorem shellIndex_injective (n : ℕ) : Function.Injective (shellIndex n) := by
  rintro ⟨j, m⟩ ⟨j', m'⟩ h
  have h1 : (j : ℕ) + m * n = j' + m' * n := by
    unfold shellIndex at h
    exact_mod_cast neg_inj.mp h
  have hj := j.isLt
  have hj' := j'.isLt
  have h2 : (j : ℕ) = j' := by
    have h3 := congrArg (· % n) h1
    simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at h3
    exact h3
  have h4 : m * n = m' * n := by
    rw [h2] at h1
    exact Nat.add_left_cancel h1
  have h5 : m = m' := Nat.eq_of_mul_eq_mul_right (by omega) h4
  exact Prod.ext (Fin.ext h2) h5

theorem exists_shellIndex_eq {n : ℕ} (hn : 0 < n) {k : ℤ} (hk : k ≤ 0) :
    ∃ p : Fin n × ℕ, shellIndex n p = k := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (N : ℤ) = -k := ⟨(-k).toNat, Int.toNat_of_nonneg (by omega)⟩
  refine ⟨(⟨N % n, Nat.mod_lt _ hn⟩, N / n), ?_⟩
  have h' : N % n + N / n * n = N := by rw [mul_comm]; exact Nat.mod_add_div N n
  have h'' : ((N % n : ℕ) : ℤ) + ((N / n : ℕ) : ℤ) * (n : ℤ) = (N : ℤ) := by exact_mod_cast h'
  show -(((N % n : ℕ) : ℤ) + ((N / n : ℕ) : ℤ) * (n : ℤ)) = k
  rw [h'', hN, neg_neg]

theorem disjoint_ordShell {k k' : ℤ} (h : k ≠ k') :
    Disjoint (ordShell k : Set F) (ordShell k') := by
  rw [Set.disjoint_left]
  intro t hk hk'
  have h1 : FML.ord F t = ((k : ℤ) : WithTop ℤ) := hk
  have h2 : FML.ord F t = ((k' : ℤ) : WithTop ℤ) := hk'
  exact h (WithTop.coe_injective (h1.symm.trans h2))

/-- The elements of order at most `1` are the shell of order `1` together with the shells of
order `-(j + m n)`. -/
theorem ordAtMost_one_eq {n : ℕ} (hn : 0 < n) :
    (ordAtMost 1 : Set F) = ordShell 1 ∪ ⋃ p : Fin n × ℕ, ordShell (shellIndex n p) := by
  ext t
  simp only [Set.mem_union, Set.mem_iUnion]
  change FML.ord F t ≤ ((1 : ℤ) : WithTop ℤ) ↔ FML.ord F t = ((1 : ℤ) : WithTop ℤ) ∨
    ∃ p : Fin n × ℕ, FML.ord F t = ((shellIndex n p : ℤ) : WithTop ℤ)
  generalize FML.ord F t = o
  induction o using WithTop.recTopCoe with
  | top => simp
  | coe m =>
    simp only [WithTop.coe_le_coe, WithTop.coe_inj]
    constructor
    · intro hm
      by_cases h1 : m = 1
      · exact Or.inl h1
      · obtain ⟨p, hp⟩ := exists_shellIndex_eq hn (show m ≤ 0 by omega)
        exact Or.inr ⟨p, hp.symm⟩
    · rintro (h1 | ⟨p, hp⟩)
      · omega
      · have := shellIndex_nonpos n p
        omega

section Sums

variable [MeasurableSpace F] [BorelSpace F]

variable (μF : Measure F) [μF.IsAddHaarMeasure] {n : ℕ} {a : F} (ha : a ≠ 0)
  (hae : FML.ord F a = ((-(n : ℤ) : ℤ) : WithTop ℤ)) {ρ : ℂ} (f : F → ℂ)

include ha hae in
/-- Under the scaling law `f(a t) = ρ |a|⁻¹ f(t)` on the shells of nonpositive order, the
integral of `f` over the shell of order `-(j + m n)` is `ρ^m` times its integral over the shell
of order `-j`. -/
theorem setIntegral_ordShell_shellIndex
    (hf : ∀ k ≤ 0, ∀ t ∈ ordShell k,
      f (a * t) = ρ * ((BaseChange.residueAbsoluteNNReal F a : ℝ) : ℂ)⁻¹ * f t)
    (p : Fin n × ℕ) :
    ∫ t in ordShell (shellIndex n p), f t ∂μF =
      (∫ t in ordShell (-((p.1 : ℕ) : ℤ)), f t ∂μF) * ρ ^ p.2 := by
  obtain ⟨j, m⟩ := p
  induction m with
  | zero =>
    simp only [shellIndex, Nat.cast_zero, zero_mul, add_zero, pow_zero, mul_one]
  | succ m ih =>
    have hk : shellIndex n (j, m + 1) = -(n : ℤ) + shellIndex n (j, m) := by
      simp only [shellIndex]
      push_cast
      ring
    have hA : ((BaseChange.residueAbsoluteNNReal F a : ℝ) : ℂ) ≠ 0 := by
      have : BaseChange.residueAbsoluteNNReal F a ≠ 0 := (map_ne_zero _).mpr ha
      exact_mod_cast this
    rw [hk, setIntegral_ordShell_mul_left_complex μF ha hae _ f _
      (hf _ (shellIndex_nonpos n (j, m))), ih]
    field_simp
    ring

include ha hae in
/-- The norm form of `setIntegral_ordShell_shellIndex`. -/
theorem setIntegral_norm_ordShell_shellIndex
    (hf : ∀ k ≤ 0, ∀ t ∈ ordShell k,
      f (a * t) = ρ * ((BaseChange.residueAbsoluteNNReal F a : ℝ) : ℂ)⁻¹ * f t)
    (p : Fin n × ℕ) :
    ∫ t in ordShell (shellIndex n p), ‖f t‖ ∂μF =
      (∫ t in ordShell (-((p.1 : ℕ) : ℤ)), ‖f t‖ ∂μF) * ‖ρ‖ ^ p.2 := by
  obtain ⟨j, m⟩ := p
  have hA : (BaseChange.residueAbsoluteNNReal F a : ℝ) ≠ 0 := by
    have : BaseChange.residueAbsoluteNNReal F a ≠ 0 := (map_ne_zero _).mpr ha
    exact_mod_cast this
  have hf' : ∀ k ≤ 0, ∀ t ∈ ordShell k, ‖f (a * t)‖ =
      (‖ρ‖ * (BaseChange.residueAbsoluteNNReal F a : ℝ)⁻¹) • ‖f t‖ := by
    intro k hk t ht
    rw [hf k hk t ht, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      NNReal.abs_eq, smul_eq_mul]
  induction m with
  | zero =>
    simp only [shellIndex, Nat.cast_zero, zero_mul, add_zero, pow_zero, mul_one]
  | succ m ih =>
    have hk : shellIndex n (j, m + 1) = -(n : ℤ) + shellIndex n (j, m) := by
      simp only [shellIndex]
      push_cast
      ring
    rw [hk, setIntegral_ordShell_mul_left μF ha hae _ (fun t => ‖f t‖) _
      (hf' _ (shellIndex_nonpos n (j, m))), ih, smul_eq_mul]
    field_simp
    ring

include ha hae in
/-- Summation of the shell integrals over the elements of order at most `1`: if `f` is
integrable on every shell and satisfies `f(a t) = ρ |a|⁻¹ f(t)` on the shells of nonpositive
order, where `a` has order `-n < 0` and `‖ρ‖ < 1`, then `f` is integrable on the elements of
order at most `1` and
`∫_{ord ≤ 1} f = ∫_{ord = 1} f + (1 - ρ)⁻¹ ∑_{j < n} ∫_{ord = -j} f`. -/
theorem integrableOn_ordAtMost_one_and_setIntegral_eq (hn : 0 < n) (hρ : ‖ρ‖ < 1)
    (hint : ∀ k : ℤ, IntegrableOn f (ordShell k) μF)
    (hf : ∀ k ≤ 0, ∀ t ∈ ordShell k,
      f (a * t) = ρ * ((BaseChange.residueAbsoluteNNReal F a : ℝ) : ℂ)⁻¹ * f t) :
    IntegrableOn f (ordAtMost 1) μF ∧
      ∫ t in ordAtMost 1, f t ∂μF = ∫ t in ordShell 1, f t ∂μF +
        (1 - ρ)⁻¹ * ∑ j : Fin n, ∫ t in ordShell (-((j : ℕ) : ℤ)), f t ∂μF := by
  let T : Fin n × ℕ → Set F := fun p => ordShell (shellIndex n p)
  have hTm : ∀ p, MeasurableSet (T p) := fun p => measurableSet_ordShell _
  have hTd : Pairwise (Function.onFun Disjoint T) := fun p q hpq =>
    disjoint_ordShell (fun h => hpq (shellIndex_injective n h))
  have hsum : Summable fun p : Fin n × ℕ => ∫ t in T p, ‖f t‖ ∂μF := by
    have h := Summable.mul_of_nonneg
      (f := fun j : Fin n => ∫ t in ordShell (-((j : ℕ) : ℤ)), ‖f t‖ ∂μF)
      (g := fun m : ℕ => ‖ρ‖ ^ m) Summable.of_finite
      (summable_geometric_of_lt_one (norm_nonneg _) hρ)
      (fun j => setIntegral_nonneg (measurableSet_ordShell _) (fun _ _ => norm_nonneg _))
      (fun m => pow_nonneg (norm_nonneg _) m)
    exact h.congr (fun p => (setIntegral_norm_ordShell_shellIndex μF ha hae f hf p).symm)
  have hU : IntegrableOn f (⋃ p, T p) μF :=
    integrableOn_iUnion_of_summable_integral_norm (fun p => hint _) hsum
  have hunion : (ordAtMost 1 : Set F) = ordShell 1 ∪ ⋃ p, T p := ordAtMost_one_eq hn
  have hdisj : Disjoint (ordShell 1 : Set F) (⋃ p, T p) := by
    rw [Set.disjoint_iUnion_right]
    intro p
    exact disjoint_ordShell (by have := shellIndex_nonpos n p; omega)
  refine ⟨?_, ?_⟩
  · rw [hunion]
    exact (hint 1).union hU
  · rw [hunion, setIntegral_union hdisj (MeasurableSet.iUnion hTm) (hint 1) hU,
      integral_iUnion hTm hTd hU]
    congr 1
    rw [tsum_congr (setIntegral_ordShell_shellIndex μF ha hae f hf),
      ← tsum_mul_tsum_of_summable_norm
        (f := fun j : Fin n => ∫ t in ordShell (-((j : ℕ) : ℤ)), f t ∂μF)
        (g := fun m : ℕ => ρ ^ m) Summable.of_finite
        (summable_norm_geometric_of_norm_lt_one hρ),
      tsum_fintype, tsum_geometric_of_norm_lt_one hρ, mul_comm]

end Sums

end Langlands.KazhdanPatterson
