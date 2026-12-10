import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Exponential series of a Lie algebra acting with factorial growth

Let `L` be a real normed space, `op : L → End V` a linear map into the endomorphisms of a real
vector space `V`, and `ι : V → H` a linear map into a real Banach space. We assume a uniform
factorial bound: there is `R > 0` such that every `v` has a constant `C` with
`‖ι (op Z₀ ⋯ op Z_{n-1} v)‖ ≤ C Rⁿ n! ∏ ‖Zᵢ‖`. Then

`opExp ι op Z v = ∑ₙ (n!)⁻¹ ι (op Z ^ n v)`

converges for `R ‖Z‖ < 1`, is real analytic in `Z` there (`hasFPowerSeriesOnBall_opExp`), and its
derivative is given by the `dexp` formula (`hasFDerivAt_opExp`).
-/

noncomputable section
set_option autoImplicit false

open Filter Topology
open scoped Nat NNReal ENNReal InnerProductSpace

namespace Langlands.Analysis

namespace OperatorExp

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  {V : Type*} [AddCommGroup V] [Module ℝ V]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  (ι : V →ₗ[ℝ] H) (op : L →ₗ[ℝ] Module.End ℝ V)

/-- The composite `op Z₀ ∘ op Z₁ ∘ ⋯ ∘ op Z_{n-1}`. -/
def word {n : ℕ} (Z : Fin n → L) : Module.End ℝ V :=
  (List.ofFn fun i => op (Z i)).prod

theorem word_const (n : ℕ) (Z : L) : word op (fun _ : Fin n => Z) = op Z ^ n := by
  simp [word]

/-- **Uniform factorial bound** with growth constant `R`. -/
def FactorialBound (R : ℝ) : Prop :=
  ∀ v : V, ∃ C : ℝ, ∀ (n : ℕ) (Z : Fin n → L),
    ‖ι (word op Z v)‖ ≤ C * R ^ n * n ! * ∏ i, ‖Z i‖

/-- The word map `(Z₀, …, Z_{n-1}) ↦ ι (op Z₀ ⋯ op Z_{n-1} v)`, as a multilinear map. -/
def wordML (n : ℕ) (v : V) : MultilinearMap ℝ (fun _ : Fin n => L) H :=
  (ι ∘ₗ LinearMap.applyₗ v).compMultilinearMap
    ((MultilinearMap.mkPiAlgebraFin ℝ n (Module.End ℝ V)).compLinearMap fun _ => op)

theorem wordML_apply (n : ℕ) (v : V) (Z : Fin n → L) : wordML ι op n v Z = ι (word op Z v) := by
  simp [wordML, word]

/-- The exponential series `∑ₙ (n!)⁻¹ ι (op Z ^ n v)`. -/
def opExp (Z : L) (v : V) : H :=
  ∑' n : ℕ, ((n ! : ℝ)⁻¹) • ι ((op Z ^ n) v)

variable {ι op}

theorem FactorialBound.exists_nonneg {R : ℝ} (h : FactorialBound ι op R) (v : V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (Z : Fin n → L),
      ‖ι (word op Z v)‖ ≤ C * R ^ n * n ! * ∏ i, ‖Z i‖ := by
  obtain ⟨C, hC⟩ := h v
  refine ⟨C, ?_, hC⟩
  have := hC 0 Fin.elim0
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, Finset.univ_eq_empty,
    Finset.prod_empty] at this
  exact (norm_nonneg _).trans this

theorem FactorialBound.norm_pow_le {R : ℝ} (h : FactorialBound ι op R) (v : V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (Z : L), ‖ι ((op Z ^ n) v)‖ ≤ C * R ^ n * n ! * ‖Z‖ ^ n := by
  obtain ⟨C, hC0, hC⟩ := h.exists_nonneg v
  refine ⟨C, hC0, fun n Z => ?_⟩
  have := hC n fun _ => Z
  rwa [word_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this

/-- The `n`-th term of the series, as a continuous multilinear map. -/
def termCML {R : ℝ} (h : FactorialBound ι op R) (v : V) (n : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => L) H :=
  ((n ! : ℝ)⁻¹) • (wordML ι op n v).mkContinuous ((h.exists_nonneg v).choose * R ^ n * n !)
    (fun Z => by
      rw [wordML_apply]
      exact (h.exists_nonneg v).choose_spec.2 n Z)

theorem termCML_apply {R : ℝ} (h : FactorialBound ι op R) (v : V) (n : ℕ) (Z : Fin n → L) :
    termCML h v n Z = ((n ! : ℝ)⁻¹) • ι (word op Z v) := by
  simp [termCML, wordML_apply]

theorem termCML_apply_const {R : ℝ} (h : FactorialBound ι op R) (v : V) (n : ℕ) (Z : L) :
    termCML h v n (fun _ => Z) = ((n ! : ℝ)⁻¹) • ι ((op Z ^ n) v) := by
  rw [termCML_apply, word_const]

theorem norm_termCML_le {R : ℝ} (hR : 0 ≤ R) (h : FactorialBound ι op R) (v : V) (n : ℕ) :
    ‖termCML h v n‖ ≤ (h.exists_nonneg v).choose * R ^ n := by
  have hC0 := (h.exists_nonneg v).choose_spec.1
  have hfac : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  unfold termCML
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hfac.le]
  calc (n ! : ℝ)⁻¹ * ‖(wordML ι op n v).mkContinuous _ _‖
      ≤ (n ! : ℝ)⁻¹ * ((h.exists_nonneg v).choose * R ^ n * n !) := by
        gcongr
        exact MultilinearMap.mkContinuous_norm_le _ (by positivity) _
    _ = (h.exists_nonneg v).choose * R ^ n := by
        field_simp

/-- The formal power series of `Z ↦ opExp ι op Z v` at `0`. -/
def series {R : ℝ} (h : FactorialBound ι op R) (v : V) : FormalMultilinearSeries ℝ L H :=
  fun n => termCML h v n

theorem summable_norm_term {R : ℝ} (hR : 0 ≤ R) (h : FactorialBound ι op R) (v : V) {Z : L}
    (hZ : R * ‖Z‖ < 1) :
    Summable fun n : ℕ => ‖((n ! : ℝ)⁻¹) • ι ((op Z ^ n) v)‖ := by
  obtain ⟨C, hC0, hC⟩ := h.norm_pow_le v
  have hg : Summable fun n : ℕ => C * (R * ‖Z‖) ^ n :=
    (summable_geometric_of_lt_one (by positivity) hZ).mul_left C
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hg
  have hfac : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hfac.le, mul_pow]
  calc (n ! : ℝ)⁻¹ * ‖ι ((op Z ^ n) v)‖ ≤ (n ! : ℝ)⁻¹ * (C * R ^ n * n ! * ‖Z‖ ^ n) := by
        gcongr
        exact hC n Z
    _ = C * (R ^ n * ‖Z‖ ^ n) := by field_simp

theorem summable_term {R : ℝ} (hR : 0 ≤ R) (h : FactorialBound ι op R) (v : V) {Z : L}
    (hZ : R * ‖Z‖ < 1) [CompleteSpace H] :
    Summable fun n : ℕ => ((n ! : ℝ)⁻¹) • ι ((op Z ^ n) v) :=
  (summable_norm_term hR h v hZ).of_norm

theorem hasSum_opExp {R : ℝ} (hR : 0 ≤ R) (h : FactorialBound ι op R) (v : V) {Z : L}
    (hZ : R * ‖Z‖ < 1) [CompleteSpace H] :
    HasSum (fun n : ℕ => ((n ! : ℝ)⁻¹) • ι ((op Z ^ n) v)) (opExp ι op Z v) :=
  (summable_term hR h v hZ).hasSum

theorem norm_opExp_le {R : ℝ} (hR : 0 ≤ R) (h : FactorialBound ι op R) (v : V) {Z : L}
    (hZ : R * ‖Z‖ < 1) [CompleteSpace H] :
    ‖opExp ι op Z v‖ ≤ ∑' n : ℕ, ‖((n ! : ℝ)⁻¹) • ι ((op Z ^ n) v)‖ :=
  norm_tsum_le_tsum_norm (summable_norm_term hR h v hZ)

/-- **Analyticity.** `Z ↦ opExp ι op Z v` is given by a power series on the ball of radius
`R⁻¹`. -/
theorem hasFPowerSeriesOnBall_opExp {R : ℝ} (hR : 0 < R) (h : FactorialBound ι op R) (v : V)
    [CompleteSpace H] :
    HasFPowerSeriesOnBall (fun Z => opExp ι op Z v) (series h v) 0 (ENNReal.ofReal R⁻¹) where
  r_le := by
    change ((Real.toNNReal R⁻¹ : ℝ≥0) : ℝ≥0∞) ≤ _
    refine (series h v).le_radius_of_bound (h.exists_nonneg v).choose fun n => ?_
    have hC0 := (h.exists_nonneg v).choose_spec.1
    rw [Real.coe_toNNReal _ (inv_pos.2 hR).le]
    calc ‖series h v n‖ * (R⁻¹) ^ n
        ≤ (h.exists_nonneg v).choose * R ^ n * (R⁻¹) ^ n := by
          gcongr
          exact norm_termCML_le hR.le h v n
      _ = (h.exists_nonneg v).choose := by
          rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hR.ne', one_pow, mul_one]
  r_pos := by simpa using hR
  hasSum := by
    intro y hy
    rw [zero_add]
    have hy' : R * ‖y‖ < 1 := by
      rw [Metric.eball_ofReal, Metric.mem_ball, dist_zero_right] at hy
      calc R * ‖y‖ < R * R⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ hR.ne'
    have := hasSum_opExp hR.le h v hy'
    refine this.congr_fun fun n => ?_
    exact termCML_apply_const h v n y

theorem analyticAt_opExp {R : ℝ} (hR : 0 < R) (h : FactorialBound ι op R) (v : V)
    [CompleteSpace H] {Z : L} (hZ : R * ‖Z‖ < 1) :
    AnalyticAt ℝ (fun Y => opExp ι op Y v) Z := by
  refine (hasFPowerSeriesOnBall_opExp hR h v).analyticAt_of_mem ?_
  rw [Metric.eball_ofReal, Metric.mem_ball, dist_zero_right]
  calc ‖Z‖ = R⁻¹ * (R * ‖Z‖) := by field_simp
    _ < R⁻¹ * 1 := by gcongr
    _ = R⁻¹ := mul_one _

/-! ### From a basis to arbitrary words -/

/-- **A factorial bound for words in a basis gives a uniform factorial bound.** Expanding every
letter `Zᵢ = ∑_b Y.repr Zᵢ b • Y_b` by multilinearity, the constant becomes `|c| κ + 1` with
`κ = ∑_b ‖Y.coord b‖`. -/
theorem factorialBound_of_basis [FiniteDimensional ℝ L] {N : ℕ} (Y : Module.Basis (Fin N) ℝ L)
    {c : ℝ} (h : ∀ v : V, ∃ C : ℝ, ∀ (n : ℕ) (a : Fin n → Fin N),
      ‖ι (word op (fun i => Y (a i)) v)‖ ≤ C * c ^ n * n !) :
    ∃ R, 0 < R ∧ FactorialBound ι op R := by
  classical
  let κ : ℝ := ∑ b, ‖LinearMap.toContinuousLinearMap (Y.coord b)‖
  have hκ : 0 ≤ κ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hcoord : ∀ (b : Fin N) (Z : L),
      |Y.repr Z b| ≤ ‖LinearMap.toContinuousLinearMap (Y.coord b)‖ * ‖Z‖ := fun b Z => by
    have := (LinearMap.toContinuousLinearMap (Y.coord b)).le_opNorm Z
    simpa [Real.norm_eq_abs] using this
  have hsum : ∀ Z : L, ∑ b, |Y.repr Z b| ≤ κ * ‖Z‖ := fun Z => by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun b _ => hcoord b Z
  refine ⟨|c| * κ + 1, by positivity, fun v => ?_⟩
  obtain ⟨C, hC⟩ := h v
  refine ⟨|C|, fun n Z => ?_⟩
  have hZ : Z = fun i => ∑ b, Y.repr (Z i) b • Y b := funext fun i => (Y.sum_repr (Z i)).symm
  have hexp : ι (word op Z v) = ∑ r : Fin n → Fin N,
      (∏ i, Y.repr (Z i) (r i)) • ι (word op (fun i => Y (r i)) v) := by
    rw [← wordML_apply]
    conv_lhs => rw [hZ]
    rw [MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [MultilinearMap.map_smul_univ, wordML_apply]
  have hCc : C * c ^ n * n ! ≤ |C| * |c| ^ n * n ! := by
    have : C * c ^ n ≤ |C| * |c| ^ n := by
      rw [← abs_pow, ← abs_mul]
      exact le_abs_self _
    exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
  rw [hexp]
  calc ‖∑ r : Fin n → Fin N, (∏ i, Y.repr (Z i) (r i)) • ι (word op (fun i => Y (r i)) v)‖
      ≤ ∑ r : Fin n → Fin N, (∏ i, |Y.repr (Z i) (r i)|) * (|C| * |c| ^ n * n !) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
        rw [norm_smul, Real.norm_eq_abs, Finset.abs_prod]
        exact mul_le_mul_of_nonneg_left ((hC n r).trans hCc)
          (Finset.prod_nonneg fun i _ => abs_nonneg _)
    _ = (∏ i, ∑ b, |Y.repr (Z i) b|) * (|C| * |c| ^ n * n !) := by
        rw [← Finset.sum_mul, Fintype.prod_sum]
    _ ≤ (∏ i, (κ * ‖Z i‖)) * (|C| * |c| ^ n * n !) := by
        gcongr with i
        exact hsum (Z i)
    _ ≤ |C| * (|c| * κ + 1) ^ n * n ! * ∏ i, ‖Z i‖ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have h1 : |c| ^ n * κ ^ n ≤ (|c| * κ + 1) ^ n := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) (by linarith) n
        have hP : 0 ≤ ∏ i, ‖Z i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
        calc κ ^ n * (∏ i, ‖Z i‖) * (|C| * |c| ^ n * n !)
            = |C| * (|c| ^ n * κ ^ n) * n ! * ∏ i, ‖Z i‖ := by ring
          _ ≤ |C| * (|c| * κ + 1) ^ n * n ! * ∏ i, ‖Z i‖ := by gcongr

/-! ### Words with one modified letter -/

theorem word_succ {n : ℕ} (Z : Fin (n + 1) → L) :
    word op Z = op (Z 0) * word op (Fin.tail Z) := by
  simp [word, List.ofFn_succ, Fin.tail]

theorem word_update_const {n : ℕ} (Z Δ : L) (i : Fin n) :
    word op (Function.update (fun _ : Fin n => Z) i Δ) =
      op Z ^ (i : ℕ) * op Δ * op Z ^ (n - 1 - i) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [word_succ]
    have ht : Fin.tail (fun _ : Fin (n + 1) => Z) = fun _ : Fin n => Z := rfl
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.tail_update_zero, ht, word_const, Function.update_self]
      simp
    · rw [Fin.tail_update_succ, ht, Function.update_of_ne (Fin.succ_ne_zero j).symm, ih j,
        Fin.val_succ, show n + 1 - 1 - (j + 1) = n - 1 - j by omega, pow_succ']
      simp only [mul_assoc]

theorem norm_pow_op_le {R : ℝ} (h : FactorialBound ι op R) (v : V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (Z X : L),
      ‖ι ((op Z ^ k) (op X v))‖ ≤ C * R ^ (k + 1) * (k + 1)! * (‖Z‖ ^ k * ‖X‖) := by
  obtain ⟨C, hC0, hC⟩ := h.exists_nonneg v
  refine ⟨C, hC0, fun k Z X => ?_⟩
  have := hC (k + 1) (Function.update (fun _ => Z) (Fin.last k) X)
  rw [word_update_const, Fin.val_last, show k + 1 - 1 - k = 0 by omega, pow_zero, mul_one,
    Fin.prod_univ_castSucc, Function.update_self] at this
  simp only [Function.update_of_ne (Fin.castSucc_lt_last _).ne, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin] at this
  simpa only [Module.End.mul_apply] using this

/-! ### An identity in associative algebras -/

section Ring

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Right minus left multiplication by `a`: `x ↦ x a - a x`. -/
def adR (a : A) : Module.End ℝ A :=
  LinearMap.mulRight ℝ a - LinearMap.mulLeft ℝ a

theorem adR_apply (a x : A) : adR a x = x * a - a * x := by
  simp [adR]

/-- `d aⁿ = ∑ₘ C(n, m) aⁿ⁻ᵐ (adR a)ᵐ d`. -/
theorem mul_pow_eq_sum (a d : A) (n : ℕ) :
    d * a ^ n = ∑ m ∈ Finset.range (n + 1),
      (n.choose m : ℝ) • (a ^ (n - m) * (adR a ^ m) d) := by
  have hc : Commute (adR a) (LinearMap.mulLeft ℝ a) :=
    ((LinearMap.commute_mulLeft_right a a).symm).sub_left (Commute.refl _)
  have hsum : LinearMap.mulRight ℝ a = adR a + LinearMap.mulLeft ℝ a := by simp [adR]
  have key : LinearMap.mulRight ℝ (a ^ n) = (adR a + LinearMap.mulLeft ℝ a) ^ n := by
    rw [← hsum, LinearMap.pow_mulRight]
  have hd := congrArg (fun f : Module.End ℝ A => f d) key
  simp only [LinearMap.mulRight_apply] at hd
  rw [hd, hc.add_pow, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [(hc.pow_pow m (n - m)).eq, Module.End.mul_apply, Module.End.mul_apply,
    Module.End.natCast_apply, LinearMap.pow_mulLeft, LinearMap.mulLeft_apply, map_nsmul,
    mul_smul_comm, Nat.cast_smul_eq_nsmul]

/-- **The derivative of a power.** `∑_{i<n} aⁱ d aⁿ⁻¹⁻ⁱ = ∑_{m<n} C(n, m+1) aⁿ⁻¹⁻ᵐ (adR a)ᵐ d`. -/
theorem sum_pow_mul_mul_pow (a d : A) (n : ℕ) :
    ∑ i ∈ Finset.range n, a ^ i * d * a ^ (n - 1 - i) =
      ∑ m ∈ Finset.range n, (n.choose (m + 1) : ℝ) • (a ^ (n - 1 - m) * (adR a ^ m) d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have h1 : ∀ i ∈ Finset.range n, a ^ (i + 1) * d * a ^ (n + 1 - 1 - (i + 1)) =
        a * (a ^ i * d * a ^ (n - 1 - i)) := by
      intro i _
      rw [show n + 1 - 1 - (i + 1) = n - 1 - i by omega, pow_succ']
      simp only [mul_assoc]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, ih, pow_zero, one_mul,
      show n + 1 - 1 - 0 = n by omega, mul_pow_eq_sum, Finset.mul_sum]
    simp_rw [Nat.choose_succ_succ', Nat.cast_add, add_smul, Finset.sum_add_distrib]
    refine (add_comm _ _).trans ?_
    congr 1
    rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_smul, add_zero]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_range.1 hm
    rw [mul_smul_comm, ← mul_assoc, ← pow_succ', show n + 1 - 1 - m = n - 1 - m + 1 by omega]

end Ring

theorem adR_pow_op (θ : L →L[ℝ] L) (Z : L)
    (hθ : ∀ X, op (θ X) = op X * op Z - op Z * op X) (m : ℕ) (X : L) :
    (adR (op Z) ^ m) (op X) = op ((θ ^ m) X) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ih, adR_apply, ← hθ, pow_succ']
    rfl

/-! ### The derivative -/

section Derivative

variable {R : ℝ}

/-- The derivative at `Z` of the `n`-th term `Y ↦ termCML h v n (fun _ => Y)`. -/
def termDeriv (h : FactorialBound ι op R) (v : V) (n : ℕ) (Z : L) : L →L[ℝ] H :=
  (termCML h v n).linearDeriv (fun _ => Z) ∘L
    ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ L

theorem hasFDerivAt_term (h : FactorialBound ι op R) (v : V) (n : ℕ) (Z : L) :
    HasFDerivAt (fun Y => termCML h v n (fun _ => Y)) (termDeriv h v n Z) Z :=
  ((termCML h v n).hasFDerivAt (fun _ => Z)).comp Z
    (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ L).hasFDerivAt

theorem termDeriv_apply (h : FactorialBound ι op R) (v : V) (n : ℕ) (Z Δ : L) :
    termDeriv h v n Z Δ = ∑ i : Fin n, termCML h v n (Function.update (fun _ => Z) i Δ) := by
  simp [termDeriv]

theorem norm_termDeriv_le {R : ℝ} (hR : 0 ≤ R) (h : FactorialBound ι op R) (v : V) (n : ℕ)
    (Z : L) : ‖termDeriv h v n Z‖ ≤ n * ((h.exists_nonneg v).choose * R ^ n) * ‖Z‖ ^ (n - 1) := by
  have hC0 := (h.exists_nonneg v).choose_spec.1
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun Δ => ?_
  rw [termDeriv_apply]
  refine (norm_sum_le _ _).trans ?_
  have hi : ∀ i : Fin n, ‖termCML h v n (Function.update (fun _ => Z) i Δ)‖ ≤
      (h.exists_nonneg v).choose * R ^ n * (‖Z‖ ^ (n - 1) * ‖Δ‖) := by
    intro i
    refine ((termCML h v n).le_opNorm _).trans ?_
    have hp : ∏ j, ‖Function.update (fun _ => Z) i Δ j‖ = ‖Z‖ ^ (n - 1) * ‖Δ‖ := by
      have : (fun j => ‖Function.update (fun _ : Fin n => Z) i Δ j‖) =
          Function.update (fun _ => ‖Z‖) i ‖Δ‖ := by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [Function.update_of_ne hj]
      rw [this, Finset.prod_update_of_mem (Finset.mem_univ i), Finset.prod_const,
        Finset.card_sdiff_of_subset (by simp), Finset.card_univ, Fintype.card_fin,
        Finset.card_singleton, mul_comm]
    rw [hp]
    gcongr
    exact norm_termCML_le hR h v n
  refine (Finset.sum_le_sum fun i _ => hi i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem summable_norm_termDeriv_bound {R : ℝ} (hR : 0 ≤ R) (C : ℝ) {r : ℝ} (hr : 0 < r)
    (hRr : R * r < 1) :
    Summable fun n : ℕ => n * (C * R ^ n) * r ^ (n - 1) := by
  have hq : ‖R * r‖ < 1 := by rwa [Real.norm_of_nonneg (by positivity)]
  have hs := (summable_pow_mul_geometric_of_norm_lt_one 1 hq).mul_left (C / r)
  refine hs.congr fun n => ?_
  rcases n with _ | n
  · simp
  · simp only [Nat.add_sub_cancel, mul_pow, pow_succ]
    field_simp

omit [NormedSpace ℝ L] in
theorem exists_radius (hR : 0 < R) {Z : L} (hZ : R * ‖Z‖ < 1) :
    ∃ r : ℝ, ‖Z‖ < r ∧ 0 < r ∧ R * r < 1 := by
  have hZR : ‖Z‖ < R⁻¹ :=
    calc ‖Z‖ = R⁻¹ * (R * ‖Z‖) := by field_simp
      _ < R⁻¹ * 1 := by gcongr
      _ = R⁻¹ := mul_one _
  refine ⟨(‖Z‖ + R⁻¹) / 2, by linarith, by linarith [norm_nonneg Z], ?_⟩
  calc R * ((‖Z‖ + R⁻¹) / 2) < R * R⁻¹ := by gcongr; linarith
    _ = 1 := mul_inv_cancel₀ hR.ne'

theorem hasFDerivAt_opExp [CompleteSpace H] (hR : 0 < R) (h : FactorialBound ι op R) (v : V)
    {Z : L} (hZ : R * ‖Z‖ < 1) :
    HasFDerivAt (fun Y => opExp ι op Y v) (∑' n, termDeriv h v n Z) Z := by
  obtain ⟨r, hZr, hr0, hRr⟩ := exists_radius hR hZ
  have hfun : (fun Y => opExp ι op Y v) = fun Y => ∑' n, termCML h v n (fun _ => Y) := by
    funext Y
    simp only [termCML_apply_const]
    rfl
  rw [hfun]
  refine hasFDerivAt_tsum_of_isPreconnected
    (summable_norm_termDeriv_bound hR.le (h.exists_nonneg v).choose hr0 hRr)
    Metric.isOpen_ball (convex_ball 0 r).isPreconnected
    (fun n Y _ => hasFDerivAt_term h v n Y) (fun n Y hY => ?_) (Metric.mem_ball_self hr0)
    ?_ (by simpa using hZr)
  · have hC0 := (h.exists_nonneg v).choose_spec.1
    refine (norm_termDeriv_le hR.le h v n Y).trans ?_
    have hY' : ‖Y‖ ≤ r := by simpa using (Metric.mem_ball.1 hY).le
    gcongr
  · simp only [termCML_apply_const]
    exact summable_term hR.le h v (Z := 0) (by simp)

theorem summable_termDeriv [CompleteSpace H] (hR : 0 < R) (h : FactorialBound ι op R) (v : V) {Z : L}
    (hZ : R * ‖Z‖ < 1) : Summable fun n => termDeriv h v n Z := by
  obtain ⟨r, hZr, hr0, hRr⟩ := exists_radius hR hZ
  refine Summable.of_norm_bounded
    (summable_norm_termDeriv_bound hR.le (h.exists_nonneg v).choose hr0 hRr) fun n => ?_
  have hC0 := (h.exists_nonneg v).choose_spec.1
  refine (norm_termDeriv_le hR.le h v n Z).trans ?_
  gcongr

end Derivative

theorem tsum_prod_eq_tsum_sum_antidiagonal {E : Type*} [NormedAddCommGroup E] {G : ℕ × ℕ → E}
    (hS : Summable G) : ∑' p, G p = ∑' n, ∑ p ∈ Finset.antidiagonal n, G p := by
  have hS' : Summable fun c => G (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd c) :=
    (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff).2 hS
  rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq G,
    Summable.tsum_sigma' (fun n => (hasSum_fintype _).summable) hS']
  refine tsum_congr fun n => ?_
  rw [tsum_fintype]
  exact Finset.sum_coe_sort (Finset.antidiagonal n) G

/-! ### The `dexp` formula -/

section Dexp

variable {R : ℝ}

theorem norm_pow_apply_le (θ : L →L[ℝ] L) (m : ℕ) (Δ : L) : ‖(θ ^ m) Δ‖ ≤ ‖θ‖ ^ m * ‖Δ‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ']
    calc ‖θ ((θ ^ m) Δ)‖ ≤ ‖θ‖ * ‖(θ ^ m) Δ‖ := θ.le_opNorm _
      _ ≤ ‖θ‖ * (‖θ‖ ^ m * ‖Δ‖) := by gcongr
      _ = ‖θ‖ ^ (m + 1) * ‖Δ‖ := by ring

theorem summable_psi_bound (θ : L →L[ℝ] L) :
    Summable fun m : ℕ => ‖θ‖ ^ m / (((m + 1)! : ℕ) : ℝ) := by
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_)
    (Real.summable_pow_div_factorial ‖θ‖)
  have h1 : (0 : ℝ) < m ! := by exact_mod_cast Nat.factorial_pos m
  have h2 : (m ! : ℝ) ≤ ((m + 1)! : ℕ) := by exact_mod_cast Nat.factorial_le (Nat.le_succ m)
  exact div_le_div_of_nonneg_left (by positivity) h1 h2

theorem norm_psi_term_le (θ : L →L[ℝ] L) (Δ : L) (m : ℕ) :
    ‖(((m + 1)! : ℕ) : ℝ)⁻¹ • (θ ^ m) Δ‖ ≤ ‖θ‖ ^ m / (((m + 1)! : ℕ) : ℝ) * ‖Δ‖ := by
  rw [norm_smul, norm_inv, Real.norm_natCast, div_eq_inv_mul, mul_assoc]
  gcongr
  exact norm_pow_apply_le θ m Δ

/-- `X ↦ (k!)⁻¹ ι (op Z ^ k (op X v))` as a continuous linear map. -/
def powOpCLM (h : FactorialBound ι op R) (v : V) (Z : L) (k : ℕ) : L →L[ℝ] H :=
  ((k ! : ℝ)⁻¹ • (ι ∘ₗ (op Z ^ k) ∘ₗ (LinearMap.applyₗ v ∘ₗ op))).mkContinuousOfExistsBound <| by
    obtain ⟨C, hC0, hC⟩ := norm_pow_op_le h v
    refine ⟨(k ! : ℝ)⁻¹ * (C * R ^ (k + 1) * (k + 1)! * ‖Z‖ ^ k), fun X => ?_⟩
    simp only [LinearMap.smul_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.applyₗ_apply_apply, norm_smul, norm_inv, Real.norm_natCast, mul_assoc]
    gcongr
    exact (hC k Z X).trans_eq (by ring)

theorem powOpCLM_apply (h : FactorialBound ι op R) (v : V) (Z : L) (k : ℕ) (X : L) :
    powOpCLM h v Z k X = (k ! : ℝ)⁻¹ • ι ((op Z ^ k) (op X v)) := by
  simp [powOpCLM]

variable [CompleteSpace L]

/-- `ψ_θ(Δ) = ∑ₘ ((m+1)!)⁻¹ θᵐ Δ`; for `θ = -ad Z` this is `((1 - e^{-ad Z}) / ad Z) Δ`. -/
def psi (θ : L →L[ℝ] L) (Δ : L) : L :=
  ∑' m : ℕ, (((m + 1)! : ℕ) : ℝ)⁻¹ • (θ ^ m) Δ

theorem summable_psi (θ : L →L[ℝ] L) (Δ : L) :
    Summable fun m : ℕ => (((m + 1)! : ℕ) : ℝ)⁻¹ • (θ ^ m) Δ :=
  Summable.of_norm_bounded ((summable_psi_bound θ).mul_right ‖Δ‖) (norm_psi_term_le θ Δ)

variable [CompleteSpace H]

/-- **The `dexp` formula.** If `θ : L → L` satisfies `op (θ X) = op X op Z - op Z op X` (for
`op` a Lie algebra representation, `θ = -ad Z`), the derivative of `Y ↦ opExp ι op Y v` at `Z`
along `Δ` is `opExp ι op Z (op (ψ_θ Δ) v)`. -/
theorem opExpDeriv_apply (hR : 0 < R) (h : FactorialBound ι op R) (v : V) {Z : L}
    (hZ : R * ‖Z‖ < 1) (θ : L →L[ℝ] L) (hθ : ∀ X, op (θ X) = op X * op Z - op Z * op X)
    (Δ : L) : (∑' n, termDeriv h v n Z) Δ = opExp ι op Z (op (psi θ Δ) v) := by
  obtain ⟨C, hC0, hC⟩ := norm_pow_op_le h v
  set G : ℕ × ℕ → H := fun p => ((p.1 ! : ℝ)⁻¹ * (((p.2 + 1)! : ℕ) : ℝ)⁻¹) •
    ι ((op Z ^ p.1) (op ((θ ^ p.2) Δ) v)) with hG_def
  have hq0 : 0 ≤ R * ‖Z‖ := by positivity
  have hGs : Summable fun p : ℕ × ℕ => ‖G p‖ := by
    have hq : ‖R * ‖Z‖‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
    have hk : Summable fun k : ℕ => C * R * ‖Δ‖ * (((k : ℝ) ^ 1 * (R * ‖Z‖) ^ k) +
        (R * ‖Z‖) ^ k) :=
      ((summable_pow_mul_geometric_of_norm_lt_one 1 hq).add
        (summable_geometric_of_lt_one hq0 (by rwa [Real.norm_of_nonneg hq0] at hq))).mul_left _
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_)
      (hk.mul_of_nonneg (summable_psi_bound θ) (fun k => by positivity) (fun m => by positivity))
    obtain ⟨k, m⟩ := p
    have hfac : (((k + 1)! : ℕ) : ℝ) = (k + 1) * k ! := by push_cast [Nat.factorial_succ]; ring
    have hk0 : (k ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have hm0 : (((m + 1)! : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (m + 1)
    simp only [hG_def, norm_smul, norm_mul, norm_inv, Real.norm_natCast]
    calc (k ! : ℝ)⁻¹ * (((m + 1)! : ℕ) : ℝ)⁻¹ * ‖ι ((op Z ^ k) (op ((θ ^ m) Δ) v))‖
        ≤ (k ! : ℝ)⁻¹ * (((m + 1)! : ℕ) : ℝ)⁻¹ *
            (C * R ^ (k + 1) * (((k + 1)! : ℕ) : ℝ) * (‖Z‖ ^ k * (‖θ‖ ^ m * ‖Δ‖))) := by
          gcongr
          exact (hC k Z _).trans (by gcongr; exact norm_pow_apply_le θ m Δ)
      _ = C * R * ‖Δ‖ * ((k : ℝ) ^ 1 * (R * ‖Z‖) ^ k + (R * ‖Z‖) ^ k) *
            (‖θ‖ ^ m / (((m + 1)! : ℕ) : ℝ)) := by
          rw [hfac]; field_simp; ring
  have hS : Summable G := hGs.of_norm
  -- the derivative side
  have hterm : ∀ n, termDeriv h v (n + 1) Z Δ = ∑ p ∈ Finset.antidiagonal n, G p := by
    intro n
    rw [termDeriv_apply]
    simp only [termCML_apply, word_update_const]
    rw [← Finset.smul_sum, ← map_sum, ← LinearMap.sum_apply,
      Fin.sum_univ_eq_sum_range (fun i => op Z ^ i * op Δ * op Z ^ (n + 1 - 1 - i)) (n + 1),
      sum_pow_mul_mul_pow, LinearMap.sum_apply, map_sum, Finset.smul_sum,
      ← Finset.Nat.sum_antidiagonal_swap]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    simp only [Prod.swap_prod_mk, hG_def, adR_pow_op θ Z hθ, LinearMap.smul_apply,
      Module.End.mul_apply, map_smul, smul_smul, show n + 1 - 1 - m = n - m by omega]
    congr 1
    rw [Nat.cast_choose ℝ (show m + 1 ≤ n + 1 by omega),
      show n + 1 - (m + 1) = n - m by omega]
    have h1 : ((n + 1)! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have h2 : (((m + 1)! : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have h3 : ((n - m)! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    field_simp
  have hzero : termDeriv h v 0 Z Δ = 0 := by simp [termDeriv_apply]
  have hanti : ∑' p, G p = ∑' n, ∑ p ∈ Finset.antidiagonal n, G p :=
    tsum_prod_eq_tsum_sum_antidiagonal hS
  -- the right-hand side
  have hrhs : opExp ι op Z (op (psi θ Δ) v) = ∑' k, ∑' m, G (k, m) := by
    refine tsum_congr fun k => ?_
    rw [← powOpCLM_apply h, psi, (powOpCLM h v Z k).map_tsum (summable_psi θ Δ)]
    refine tsum_congr fun m => ?_
    rw [map_smul, powOpCLM_apply, smul_smul, hG_def]
    ring_nf
  have hmap := (ContinuousLinearMap.apply ℝ H Δ).map_tsum (summable_termDeriv hR h v hZ)
  simp only [ContinuousLinearMap.apply_apply] at hmap
  have hs2 : Summable fun n => termDeriv h v n Z Δ := by
    simpa using (ContinuousLinearMap.apply ℝ H Δ).summable (summable_termDeriv hR h v hZ)
  rw [hmap, hs2.tsum_eq_zero_add]
  simp only [hzero, zero_add, hterm, hrhs, ← hanti]
  exact (hS.tsum_prod' fun k => hS.prod_factor k)

/-- The derivative of `t ↦ opExp ι op (μ t) v` along a differentiable curve `μ`. -/
theorem hasDerivAt_opExp_comp (hR : 0 < R) (h : FactorialBound ι op R) (v : V) {μ : ℝ → L}
    {μ' : L} {t : ℝ} (hμ : HasDerivAt μ μ' t) (hZ : R * ‖μ t‖ < 1) (θ : L →L[ℝ] L)
    (hθ : ∀ X, op (θ X) = op X * op (μ t) - op (μ t) * op X) :
    HasDerivAt (fun s => opExp ι op (μ s) v) (opExp ι op (μ t) (op (psi θ μ') v)) t := by
  have := (hasFDerivAt_opExp hR h v hZ).comp_hasDerivAt t hμ
  rwa [opExpDeriv_apply hR h v hZ θ hθ] at this

end Dexp

/-! ### Vanishing from a derivative recursion -/

/-- Let `D s : V → H` satisfy, for `s ∈ [0, t]`, `d/ds (D s u) = D s (op Y u)` and
`‖D s u‖ ≤ M ‖ι u‖`, and let `D 0 = 0`. Then `D t w = 0` if `0 ≤ t` and `R ‖Y‖ t < 1`: by induction on `N`,
`‖D s (op Y ^ k w)‖ ≤ M C (R ‖Y‖)^(k+N) (k+N)! s^N / N!` on `[0, t]`. -/
theorem eq_zero_of_hasDerivAt_op {R : ℝ} (hR : 0 ≤ R) (h : FactorialBound ι op R) {Y : L}
    (D : ℝ → V → H) {t : ℝ}
    (hD : ∀ s ∈ Set.Icc 0 t, ∀ u, HasDerivAt (fun s => D s u) (D s (op Y u)) s)
    (hD0 : ∀ u, D 0 u = 0) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ s ∈ Set.Icc 0 t, ∀ u, ‖D s u‖ ≤ M * ‖ι u‖)
    (w : V) (ht : 0 ≤ t) (hRt : R * ‖Y‖ * t < 1) : D t w = 0 := by
  obtain ⟨C, hC0, hC⟩ := h.norm_pow_le w
  have key : ∀ N k, ∀ s ∈ Set.Icc 0 t, ‖D s ((op Y ^ k) w)‖ ≤
      M * C * (R * ‖Y‖) ^ (k + N) * (k + N)! * s ^ N / N ! := by
    intro N
    induction N with
    | zero =>
      intro k s hs
      calc ‖D s ((op Y ^ k) w)‖ ≤ M * ‖ι ((op Y ^ k) w)‖ := hM s hs _
        _ ≤ M * (C * R ^ k * k ! * ‖Y‖ ^ k) := by gcongr; exact hC k Y
        _ = M * C * (R * ‖Y‖) ^ (k + 0) * (k + 0)! * s ^ 0 / (0 : ℕ)! := by
          simp only [add_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
            mul_pow]
          ring
    | succ N ih =>
      intro k s hs
      have hcont : ContinuousOn (fun s => D s ((op Y ^ k) w)) (Set.Icc 0 t) :=
        fun x hx => (hD x hx _).continuousAt.continuousWithinAt
      have hder : ∀ x ∈ Set.Ico 0 t, HasDerivWithinAt (fun s => D s ((op Y ^ k) w))
          (D x ((op Y ^ (k + 1)) w)) (Set.Ici x) x := by
        intro x hx
        have := (hD x ⟨hx.1, hx.2.le⟩ ((op Y ^ k) w)).hasDerivWithinAt (s := Set.Ici x)
        rwa [← Module.End.mul_apply, ← pow_succ'] at this
      set K := M * C * (R * ‖Y‖) ^ (k + (N + 1)) * (k + (N + 1))! with hK
      have hB : ∀ x, HasDerivAt (fun s => K * s ^ (N + 1) / ((N + 1)! : ℝ))
          (K * x ^ N / (N ! : ℝ)) x := by
        intro x
        have := ((hasDerivAt_pow (N + 1) x).const_mul K).div_const ((N + 1)! : ℝ)
        convert this using 1
        have h1 : (N ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
        rw [Nat.factorial_succ]
        push_cast
        field_simp
      refine image_norm_le_of_norm_deriv_right_le_deriv_boundary hcont hder ?_ hB ?_ hs
      · simp [hD0]
      · intro x hx
        have := ih (k + 1) x ⟨hx.1, hx.2.le⟩
        rwa [show k + 1 + N = k + (N + 1) by omega] at this
  have hlim : ∀ N : ℕ, ‖D t w‖ ≤ M * C * (R * ‖Y‖ * t) ^ N := fun N => by
    have := key N 0 t ⟨ht, le_rfl⟩
    simp only [pow_zero, Module.End.one_apply, zero_add] at this
    have hN : (N ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
    calc ‖D t w‖ ≤ M * C * (R * ‖Y‖) ^ N * N ! * t ^ N / N ! := this
      _ = M * C * (R * ‖Y‖ * t) ^ N := by field_simp; ring
  have htend : Tendsto (fun N : ℕ => M * C * (R * ‖Y‖ * t) ^ N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hRt).const_mul (M * C)
  exact norm_le_zero_iff.1 (ge_of_tendsto' htend hlim)

/-- The global form of `eq_zero_of_hasDerivAt_op`: without a smallness condition on `t`, the
hypotheses on `[0, t]` force `D s = 0` for every `s ∈ [0, t]`. Choose `τ > 0` with `R ‖Y‖ τ < 1`
and apply the local statement to the shifted families `r ↦ D (n τ + r)`, by induction on `n`. -/
theorem eq_zero_of_hasDerivAt_op_global {R : ℝ} (hR : 0 ≤ R) (h : FactorialBound ι op R) {Y : L}
    (D : ℝ → V → H) {t : ℝ}
    (hD : ∀ s ∈ Set.Icc 0 t, ∀ u, HasDerivAt (fun s => D s u) (D s (op Y u)) s)
    (hD0 : ∀ u, D 0 u = 0) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ s ∈ Set.Icc 0 t, ∀ u, ‖D s u‖ ≤ M * ‖ι u‖) :
    ∀ s ∈ Set.Icc 0 t, ∀ w, D s w = 0 := by
  set τ : ℝ := (R * ‖Y‖ + 1)⁻¹ with hτ
  have hRY : 0 ≤ R * ‖Y‖ := by positivity
  have hτ0 : 0 < τ := by positivity
  have hRτ : R * ‖Y‖ * τ < 1 := by
    rw [hτ, ← div_eq_mul_inv, div_lt_one (by positivity)]
    linarith
  have step : ∀ n : ℕ, ∀ s ∈ Set.Icc 0 t, s ≤ n * τ → ∀ w, D s w = 0 := by
    intro n
    induction n with
    | zero =>
      intro s hs hsn w
      have : s = 0 := le_antisymm (by simpa using hsn) hs.1
      subst this
      exact hD0 w
    | succ n ih =>
      intro s hs hsn w
      by_cases hle : s ≤ n * τ
      · exact ih s hs hle w
      rw [not_le] at hle
      set a : ℝ := n * τ with ha
      have ha0 : 0 ≤ a := by positivity
      have hat : a ∈ Set.Icc 0 t := ⟨ha0, hle.le.trans hs.2⟩
      have hmem : ∀ r ∈ Set.Icc 0 (s - a), a + r ∈ Set.Icc 0 t := fun r hr =>
        ⟨by linarith [hr.1], by linarith [hr.2, hs.2]⟩
      have hsa : s - a ≤ τ := by push_cast at hsn; linarith
      have := eq_zero_of_hasDerivAt_op hR h (fun r u => D (a + r) u)
        (fun r hr u => HasDerivAt.comp_const_add a r (hD (a + r) (hmem r hr) u))
        (fun u => by simpa using ih a hat le_rfl u) hM0 (fun r hr u => hM _ (hmem r hr) u) w
        (by linarith) (lt_of_le_of_lt (by gcongr) hRτ)
      simpa using this
  intro s hs w
  obtain ⟨n, hn⟩ := exists_nat_ge (s / τ)
  exact step n s hs (by rwa [div_le_iff₀ hτ0] at hn) w

end OperatorExp

/-! ### Isometry -/

namespace OperatorExp

section Isometry

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  {V : Type*} [AddCommGroup V] [Module ℝ V]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : V →ₗ[ℝ] E} {op : L →ₗ[ℝ] Module.End ℝ V} {R : ℝ}

theorem inner_pow_pow
    (hskew : ∀ (X : L) (u u' : V), ⟪ι (op X u), ι u'⟫_ℝ = -⟪ι u, ι (op X u')⟫_ℝ)
    (X : L) (u u' : V) (a b : ℕ) :
    ⟪ι ((op X ^ a) u), ι ((op X ^ b) u')⟫_ℝ = (-1) ^ b * ⟪ι ((op X ^ (a + b)) u), ι u'⟫_ℝ := by
  induction b generalizing a with
  | zero => simp
  | succ b ih =>
    have e1 := hskew X ((op X ^ a) u) ((op X ^ b) u')
    have e2 : op X ((op X ^ a) u) = (op X ^ (a + 1)) u := by rw [pow_succ', Module.End.mul_apply]
    rw [e2, ih (a + 1), show a + 1 + b = a + (b + 1) by omega] at e1
    rw [pow_succ' (op X) b, Module.End.mul_apply, pow_succ (-1 : ℝ) b]
    linear_combination e1

theorem sum_antidiagonal_inv_factorial (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal n, ((p.1 ! : ℝ)⁻¹ * (p.2 ! : ℝ)⁻¹ * (-1) ^ p.2) =
      if n = 0 then 1 else 0 := by
  rw [← Finset.Nat.sum_antidiagonal_swap]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (b ! : ℝ)⁻¹ * (a ! : ℝ)⁻¹ * (-1) ^ a)]
  have hn : (n ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have e : ∀ k ∈ Finset.range n.succ, ((n - k)! : ℝ)⁻¹ * (k ! : ℝ)⁻¹ * (-1) ^ k =
      (n ! : ℝ)⁻¹ * (((-1) ^ k * n.choose k : ℤ) : ℝ) := by
    intro k hk
    have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have h1 : ((n - k)! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have h2 : (k ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    push_cast
    rw [Nat.cast_choose ℝ hk']
    field_simp
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, ← Int.cast_sum, Int.alternating_sum_range_choose]
  split_ifs with h0
  · subst h0; simp
  · simp

/-- **Isometry.** If every `op X` is skew for the real inner product pulled back by `ι`, then
`⟪opExp X u, opExp X u'⟫ = ⟪ι u, ι u'⟫` for `R ‖X‖ < 1`. -/
theorem inner_opExp_opExp [CompleteSpace E] (hR : 0 ≤ R) (h : FactorialBound ι op R)
    (hskew : ∀ (X : L) (u u' : V), ⟪ι (op X u), ι u'⟫_ℝ = -⟪ι u, ι (op X u')⟫_ℝ)
    {X : L} (hX : R * ‖X‖ < 1) (u u' : V) :
    ⟪opExp ι op X u, opExp ι op X u'⟫_ℝ = ⟪ι u, ι u'⟫_ℝ := by
  set x : ℕ → E := fun a => ((a ! : ℝ)⁻¹) • ι ((op X ^ a) u) with hx_def
  set y : ℕ → E := fun b => ((b ! : ℝ)⁻¹) • ι ((op X ^ b) u') with hy_def
  have hx := summable_norm_term hR h u hX
  have hy := summable_norm_term hR h u' hX
  have hP : Summable fun p : ℕ × ℕ => ⟪x p.1, y p.2⟫_ℝ :=
    Summable.of_norm_bounded
      (hx.mul_of_nonneg hy (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
      (fun p => by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
  have hin : ∀ (z : E) {f : ℕ → E}, Summable f → ⟪z, ∑' i, f i⟫_ℝ = ∑' i, ⟪z, f i⟫_ℝ :=
    fun z f hf => by simpa using (innerSL ℝ z).map_tsum hf
  have h1 : ⟪opExp ι op X u, opExp ι op X u'⟫_ℝ = ∑' a, ∑' b, ⟪x a, y b⟫_ℝ := by
    change ⟪∑' a, x a, ∑' b, y b⟫_ℝ = _
    rw [real_inner_comm, hin _ hx.of_norm]
    refine tsum_congr fun a => ?_
    rw [real_inner_comm, hin _ hy.of_norm]
  rw [h1, ← hP.tsum_prod' (fun a => hP.prod_factor a), tsum_prod_eq_tsum_sum_antidiagonal hP]
  have h4 : ∀ n, ∑ p ∈ Finset.antidiagonal n, ⟪x p.1, y p.2⟫_ℝ =
      if n = 0 then ⟪ι u, ι u'⟫_ℝ else 0 := by
    intro n
    have e : ∀ p ∈ Finset.antidiagonal n, ⟪x p.1, y p.2⟫_ℝ =
        ((p.1 ! : ℝ)⁻¹ * (p.2 ! : ℝ)⁻¹ * (-1) ^ p.2) * ⟪ι ((op X ^ n) u), ι u'⟫_ℝ := by
      intro p hp
      rw [Finset.mem_antidiagonal] at hp
      simp only [hx_def, hy_def, real_inner_smul_left, real_inner_smul_right,
        inner_pow_pow hskew, hp]
      ring
    rw [Finset.sum_congr rfl e, ← Finset.sum_mul, sum_antidiagonal_inv_factorial]
    split_ifs with h0
    · subst h0; simp
    · simp
  simp only [h4]
  exact tsum_ite_eq 0 _

end Isometry

end OperatorExp

end Langlands.Analysis
