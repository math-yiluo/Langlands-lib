import Langlands.Analysis.SeveralComplex.KummerDecomposition
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.Convex
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! # Kummer lifts of finite coverings of punctured polydiscs

Let `D*` be the punctured polydisc of points of `ι → ℂ` whose coordinates have norm `< ε` and
whose coordinates indexed by a finite set `S` are nonzero, and let `p : E → ι → ℂ` be a covering
map over `D*` with finite fibres. The monodromy group is a finite quotient of `ℤ ^ S`. For
`N > 0` divisible by the order of every monodromy permutation, the covering becomes trivial
after pulling back along the Kummer map `w ↦ (w i ^ N)_{i ∈ S}`. This file constructs the
resulting sections, the *Kummer lifts*, and their behaviour under the roots of unity. -/

noncomputable section

open Set Filter Topology Function

namespace Langlands.Analysis.SeveralComplex

variable {ι : Type*} [DecidableEq ι]

/-! ### Domains -/

/-- The punctured polydisc: points whose coordinates have norm `< ε` and whose coordinates
indexed by `S` are nonzero. -/
def puncturedPolydisc (S : Finset ι) (ε : ℝ) : Set (ι → ℂ) :=
  {w | (∀ i, ‖w i‖ < ε) ∧ ∀ i ∈ S, w i ≠ 0}

/-- The logarithmic domain: points whose coordinates indexed by `S` have real part
`< log ε` and whose other coordinates have norm `< ε`. -/
def logDomain (S : Finset ι) (ε : ℝ) : Set (ι → ℂ) :=
  {x | (∀ i ∈ S, (x i).re < Real.log ε) ∧ ∀ i ∉ S, ‖x i‖ < ε}

/-- The exponential in the coordinates indexed by `S`. -/
def expMap (S : Finset ι) (x : ι → ℂ) : ι → ℂ :=
  fun i => if i ∈ S then Complex.exp (x i) else x i

/-- Translation by `2πi n i` in the coordinates `i ∈ S`. -/
def logShift (S : Finset ι) (n : ι → ℤ) (x : ι → ℂ) : ι → ℂ :=
  fun i => x i + if i ∈ S then (n i : ℂ) * (2 * Real.pi * Complex.I) else 0

/-- The exponents `N` on `S` and `1` off `S`. -/
def kummerExponents (S : Finset ι) (N : ℕ) : ι → ℕ := fun i => if i ∈ S then N else 1

omit [DecidableEq ι] in
theorem isOpen_puncturedPolydisc [Fintype ι] (S : Finset ι) (ε : ℝ) : IsOpen (puncturedPolydisc S ε) := by
  have h1 : IsOpen {w : ι → ℂ | ∀ i, ‖w i‖ < ε} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i).norm continuous_const
  exact h1.inter (isOpen_setOf_forall_ne_zero S)

theorem isOpen_logDomain [Fintype ι] (S : Finset ι) (ε : ℝ) : IsOpen (logDomain S ε) := by
  have h1 : {x : ι → ℂ | ∀ i ∈ S, (x i).re < Real.log ε} =
      ⋂ i ∈ S, {x : ι → ℂ | (x i).re < Real.log ε} := by
    ext x; simp
  have h2 : {x : ι → ℂ | ∀ i ∉ S, ‖x i‖ < ε} = ⋂ i ∈ Sᶜ, {x : ι → ℂ | ‖x i‖ < ε} := by
    ext x; simp
  have : logDomain S ε = {x : ι → ℂ | ∀ i ∈ S, (x i).re < Real.log ε} ∩
      {x : ι → ℂ | ∀ i ∉ S, ‖x i‖ < ε} := rfl
  rw [this, h1, h2]
  exact (isOpen_biInter_finset fun i _ =>
      isOpen_lt (Complex.continuous_re.comp (continuous_apply i)) continuous_const).inter
    (isOpen_biInter_finset fun i _ => isOpen_lt (continuous_apply i).norm continuous_const)

omit [DecidableEq ι] in
theorem convex_logDomain (S : Finset ι) (ε : ℝ) : Convex ℝ (logDomain S ε) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have := (convex_halfSpace_re_lt (Real.log ε)) (hx.1 i hi) (hy.1 i hi) ha hb hab
    simpa using this
  · have := (convex_ball (0 : ℂ) ε) (mem_ball_zero_iff.2 (hx.2 i hi))
      (mem_ball_zero_iff.2 (hy.2 i hi)) ha hb hab
    simpa using this

/-- The base point of the logarithmic domain. -/
def logBase (S : Finset ι) (ε : ℝ) : ι → ℂ :=
  fun i => if i ∈ S then ((Real.log ε - 1 : ℝ) : ℂ) else 0

theorem logBase_mem {S : Finset ι} {ε : ℝ} (hε : 0 < ε) : logBase S ε ∈ logDomain S ε := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · simp [logBase, hi]
  · simp [logBase, hi, hε]

theorem continuous_expMap (S : Finset ι) : Continuous (expMap S) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i ∈ S
  · simp only [expMap, hi, ite_true]
    exact Complex.continuous_exp.comp (continuous_apply i)
  · simp only [expMap, hi, ite_false]
    exact continuous_apply i

theorem expMap_mem {S : Finset ι} {ε : ℝ} (hε : 0 < ε) {x : ι → ℂ} (hx : x ∈ logDomain S ε) :
    expMap S x ∈ puncturedPolydisc S ε := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · by_cases hi : i ∈ S
    · simp only [expMap, hi, ite_true, Complex.norm_exp]
      calc Real.exp (x i).re < Real.exp (Real.log ε) := Real.exp_lt_exp.2 (hx.1 i hi)
        _ = ε := Real.exp_log hε
    · simpa [expMap, hi] using hx.2 i hi
  · simp only [expMap, hi, ite_true]
    exact Complex.exp_ne_zero _

theorem logShift_mem {S : Finset ι} {ε : ℝ} (n : ι → ℤ) {x : ι → ℂ} (hx : x ∈ logDomain S ε) :
    logShift S n x ∈ logDomain S ε := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · simpa [logShift, hi] using hx.1 i hi
  · simpa [logShift, hi] using hx.2 i hi

theorem continuous_logShift (S : Finset ι) (n : ι → ℤ) : Continuous (logShift S n) :=
  continuous_pi fun i => (continuous_apply i).add continuous_const

theorem expMap_logShift (S : Finset ι) (n : ι → ℤ) (x : ι → ℂ) :
    expMap S (logShift S n x) = expMap S x := by
  funext i
  by_cases hi : i ∈ S
  · simp only [expMap, logShift, hi, ite_true, Complex.exp_add,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · simp [expMap, logShift, hi]

theorem logShift_add (S : Finset ι) (n n' : ι → ℤ) (x : ι → ℂ) :
    logShift S (n + n') x = logShift S n (logShift S n' x) := by
  funext i
  by_cases hi : i ∈ S
  · simp only [logShift, hi, ite_true, Pi.add_apply, Int.cast_add]
    ring
  · simp [logShift, hi]

theorem logShift_zero (S : Finset ι) (x : ι → ℂ) : logShift S 0 x = x := by
  funext i
  simp [logShift]

/-- The exponential maps the logarithmic domain onto the punctured polydisc. -/
theorem exists_expMap_eq {S : Finset ι} {ε : ℝ} {z : ι → ℂ} (hz : z ∈ puncturedPolydisc S ε) :
    ∃ x ∈ logDomain S ε, expMap S x = z := by
  refine ⟨fun i => if i ∈ S then Complex.log (z i) else z i, ⟨fun i hi => ?_, fun i hi => ?_⟩,
    ?_⟩
  · simp only [hi, ite_true, Complex.log_re]
    exact Real.log_lt_log (norm_pos_iff.2 (hz.2 i hi)) (hz.1 i)
  · simpa [hi] using hz.1 i
  · funext i
    by_cases hi : i ∈ S
    · simp [expMap, hi, Complex.exp_log (hz.2 i hi)]
    · simp [expMap, hi]

/-! ### Local inverses of the Kummer map -/

/-- For `N > 0` and `w i ≠ 0` at every `i ∈ S`, a local inverse of the Kummer map
`w ↦ (w i ^ N)_{i ∈ S}` near the image of `w`. -/
def kummerRoot (S : Finset ι) (N : ℕ) (w z : ι → ℂ) : ι → ℂ :=
  fun i => if i ∈ S then w i * (z i / w i ^ N) ^ ((N : ℂ)⁻¹) else z i

theorem kummerMap_kummerRoot {S : Finset ι} {N : ℕ} (hN : N ≠ 0) {w : ι → ℂ}
    (hw : ∀ i ∈ S, w i ≠ 0) (z : ι → ℂ) :
    kummerMap (kummerExponents S N) (kummerRoot S N w z) = z := by
  funext i
  by_cases hi : i ∈ S
  · simp only [kummerMap, kummerExponents, kummerRoot, hi, ite_true, mul_pow,
      Complex.cpow_nat_inv_pow _ hN]
    field_simp [pow_ne_zero N (hw i hi)]
  · simp [kummerMap, kummerExponents, kummerRoot, hi]

theorem kummerRoot_kummerMap {S : Finset ι} {N : ℕ} {w : ι → ℂ} (hw : ∀ i ∈ S, w i ≠ 0) :
    kummerRoot S N w (kummerMap (kummerExponents S N) w) = w := by
  funext i
  by_cases hi : i ∈ S
  · simp [kummerMap, kummerExponents, kummerRoot, hi, div_self (pow_ne_zero N (hw i hi)),
      Complex.one_cpow]
  · simp [kummerMap, kummerExponents, kummerRoot, hi]

theorem eventually_differentiableAt_kummerRoot [Fintype ι] {S : Finset ι} {N : ℕ} {w : ι → ℂ}
    (hw : ∀ i ∈ S, w i ≠ 0) :
    ∀ᶠ z in 𝓝 (kummerMap (kummerExponents S N) w), DifferentiableAt ℂ (kummerRoot S N w) z := by
  have hopen : ∀ i ∈ S, ∀ᶠ z in 𝓝 (kummerMap (kummerExponents S N) w),
      z i / w i ^ N ∈ Complex.slitPlane := by
    intro i hi
    have hc : ContinuousAt (fun z : ι → ℂ => z i / w i ^ N) (kummerMap (kummerExponents S N) w) :=
      ((continuous_apply i).div_const _).continuousAt
    have h1 : (kummerMap (kummerExponents S N) w) i / w i ^ N = 1 := by
      simp [kummerMap, kummerExponents, hi, div_self (pow_ne_zero N (hw i hi))]
    exact hc.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by
      show (kummerMap (kummerExponents S N) w) i / w i ^ N ∈ Complex.slitPlane
      rw [h1]; exact Complex.one_mem_slitPlane))
  have hall : ∀ᶠ z in 𝓝 (kummerMap (kummerExponents S N) w),
      ∀ i ∈ S, z i / w i ^ N ∈ Complex.slitPlane :=
    (Filter.eventually_all_finset S).2 hopen
  filter_upwards [hall] with z hz
  rw [differentiableAt_pi]
  intro i
  by_cases hi : i ∈ S
  · simp only [kummerRoot, hi, ite_true]
    have h1 : DifferentiableAt ℂ (fun y : ι → ℂ => y i / w i ^ N) z :=
      by fun_prop
    exact (h1.cpow_const (c := ((N : ℂ)⁻¹)) (hz i hi)).const_mul _
  · simp only [kummerRoot, hi, ite_false]
    exact differentiableAt_apply i z

/-! ### Lifts through the exponential -/

section Lifts

variable [Fintype ι] {E : Type*} [TopologicalSpace E] {p : E → ι → ℂ} {S : Finset ι} {ε : ℝ}

/-- The exponential map on the logarithmic domain, as a continuous map. -/
def expMapOn (S : Finset ι) (ε : ℝ) : C(logDomain S ε, ι → ℂ) :=
  ⟨fun x => expMap S x.1, (continuous_expMap S).comp continuous_subtype_val⟩

theorem existsUnique_lift (hε : 0 < ε) (hp : IsCoveringMapOn p (puncturedPolydisc S ε))
    (a : logDomain S ε) {e : E} (he : p e = expMap S a.1) :
    ∃! F : C(logDomain S ε, E), F a = e ∧ p ∘ F = expMapOn S ε := by
  have : ContractibleSpace (logDomain S ε) :=
    (convex_logDomain S ε).contractibleSpace ⟨_, logBase_mem hε⟩
  have : LocallyPathConnectedSpace (logDomain S ε) :=
    (convex_logDomain S ε).locallyPathConnectedSpace
  exact hp.existsUnique_continuousMap_lifts (expMapOn S ε) he fun x => expMap_mem hε x.2

theorem lift_unique (hε : 0 < ε) (hp : IsCoveringMapOn p (puncturedPolydisc S ε))
    {F G : C(logDomain S ε, E)} (hF : p ∘ F = expMapOn S ε) (hG : p ∘ G = expMapOn S ε)
    {a : logDomain S ε} (h : F a = G a) : F = G := by
  have he : p (F a) = expMap S a.1 := congrFun hF a
  exact (existsUnique_lift hε hp a he).unique ⟨rfl, hF⟩ ⟨h.symm, hG⟩

end Lifts

/-! ### Logarithms, rescaling and roots of unity -/

section LogMaps

variable {S : Finset ι} {ε : ℝ}

theorem mem_logDomain_iff (hε : 0 < ε) {x : ι → ℂ} :
    x ∈ logDomain S ε ↔ expMap S x ∈ puncturedPolydisc S ε := by
  refine ⟨expMap_mem hε, fun h => ⟨fun i hi => ?_, fun i hi => ?_⟩⟩
  · have := h.1 i
    simp only [expMap, hi, ite_true, Complex.norm_exp] at this
    exact (Real.lt_log_iff_exp_lt hε).2 this
  · simpa [expMap, hi] using h.1 i

theorem expMap_ne_zero (S : Finset ι) (x : ι → ℂ) : ∀ i ∈ S, expMap S x i ≠ 0 := by
  intro i hi
  simp only [expMap, hi, ite_true]
  exact Complex.exp_ne_zero _

/-- The principal logarithm in the coordinates indexed by `S`. -/
def logMap (S : Finset ι) (w : ι → ℂ) : ι → ℂ :=
  fun i => if i ∈ S then Complex.log (w i) else w i

theorem expMap_logMap {w : ι → ℂ} (hw : ∀ i ∈ S, w i ≠ 0) : expMap S (logMap S w) = w := by
  funext i
  by_cases hi : i ∈ S
  · simp [expMap, logMap, hi, Complex.exp_log (hw i hi)]
  · simp [expMap, logMap, hi]

/-- When `w₀ i ≠ 0` for every `i ∈ S`, a branch of the logarithm in the coordinates
indexed by `S` that is continuous near `w₀`. -/
def logMapAt (S : Finset ι) (w₀ w : ι → ℂ) : ι → ℂ :=
  fun i => if i ∈ S then Complex.log (w₀ i) + Complex.log (w i / w₀ i) else w i

theorem expMap_logMapAt {w₀ w : ι → ℂ} (hw₀ : ∀ i ∈ S, w₀ i ≠ 0) (hw : ∀ i ∈ S, w i ≠ 0) :
    expMap S (logMapAt S w₀ w) = w := by
  funext i
  by_cases hi : i ∈ S
  · have h1 : w i / w₀ i ≠ 0 := div_ne_zero (hw i hi) (hw₀ i hi)
    simp only [expMap, logMapAt, hi, ite_true, Complex.exp_add, Complex.exp_log (hw₀ i hi),
      Complex.exp_log h1]
    field_simp [hw₀ i hi]
  · simp [expMap, logMapAt, hi]

theorem continuousAt_logMapAt {w₀ : ι → ℂ} (hw₀ : ∀ i ∈ S, w₀ i ≠ 0) :
    ContinuousAt (logMapAt S w₀) w₀ := by
  refine continuousAt_pi.2 fun i => ?_
  by_cases hi : i ∈ S
  · simp only [logMapAt, hi, ite_true]
    have h1 : w₀ i / w₀ i ∈ Complex.slitPlane := by
      rw [div_self (hw₀ i hi)]; exact Complex.one_mem_slitPlane
    exact ContinuousAt.add continuousAt_const (ContinuousAt.comp (g := Complex.log)
      (continuousAt_clog h1) ((continuous_apply i).div_const _).continuousAt)
  · simp only [logMapAt, hi, ite_false]
    exact (continuous_apply i).continuousAt

/-- Two points with the same image under `expMap` differ by a translation `logShift`. -/
theorem exists_logShift_of_expMap_eq {x y : ι → ℂ} (h : expMap S x = expMap S y) :
    ∃ n : ι → ℤ, x = logShift S n y := by
  have : ∀ i, ∃ n : ℤ,
      x i = y i + if i ∈ S then (n : ℂ) * (2 * Real.pi * Complex.I) else 0 := by
    intro i
    have hx := congrFun h i
    by_cases hi : i ∈ S
    · simp only [expMap, hi, ite_true] at hx
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hx
      exact ⟨n, by simpa [hi] using hn⟩
    · simp only [expMap, hi, ite_false] at hx
      exact ⟨0, by simp [hi, hx]⟩
  choose n hn using this
  exact ⟨n, funext hn⟩

/-- Multiplication by `N` in the coordinates indexed by `S`. -/
def scaleMap (S : Finset ι) (N : ℕ) (x : ι → ℂ) : ι → ℂ :=
  fun i => if i ∈ S then (N : ℂ) * x i else x i

theorem continuous_scaleMap (S : Finset ι) (N : ℕ) : Continuous (scaleMap S N) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i ∈ S
  · simp only [scaleMap, hi, ite_true]
    exact continuous_const.mul (continuous_apply i)
  · simp only [scaleMap, hi, ite_false]
    exact continuous_apply i

theorem scaleMap_logShift (S : Finset ι) (N : ℕ) (n : ι → ℤ) (x : ι → ℂ) :
    scaleMap S N (logShift S n x) = logShift S (N • n) (scaleMap S N x) := by
  funext i
  by_cases hi : i ∈ S
  · simp only [scaleMap, logShift, hi, ite_true, Pi.smul_apply, nsmul_eq_mul, Int.cast_mul,
      Int.cast_natCast]
    ring
  · simp [scaleMap, logShift, hi]

theorem expMap_scaleMap (S : Finset ι) (N : ℕ) (x : ι → ℂ) :
    expMap S (scaleMap S N x) = kummerMap (kummerExponents S N) (expMap S x) := by
  funext i
  by_cases hi : i ∈ S
  · simp [expMap, scaleMap, kummerMap, kummerExponents, hi, Complex.exp_nat_mul]
  · simp [expMap, scaleMap, kummerMap, kummerExponents, hi]

/-- Translation by `2πi k i / N` in the coordinates `i ∈ S`; under `expMap` it becomes
multiplication by powers of `exp (2πi / N)`. -/
def rootShift (S : Finset ι) (N : ℕ) (k : ι → ℕ) (x : ι → ℂ) : ι → ℂ :=
  fun i => x i + if i ∈ S then (k i : ℂ) * (2 * Real.pi * Complex.I / N) else 0

theorem expMap_rootShift (S : Finset ι) (N : ℕ) (k : ι → ℕ) (x : ι → ℂ) :
    expMap S (rootShift S N k x) = rootsMul (kummerExponents S N) k (expMap S x) := by
  funext i
  by_cases hi : i ∈ S
  · simp only [expMap, rootShift, rootsMul, kummerExponents, hi, ite_true, Complex.exp_add,
      Complex.exp_nat_mul, unitRoot]
    ring
  · simp [expMap, rootShift, rootsMul, kummerExponents, hi, unitRoot, Complex.exp_two_pi_mul_I]

theorem scaleMap_rootShift (S : Finset ι) {N : ℕ} (hN : N ≠ 0) (k : ι → ℕ) (x : ι → ℂ) :
    scaleMap S N (rootShift S N k x) = logShift S (fun i => (k i : ℤ)) (scaleMap S N x) := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  funext i
  by_cases hi : i ∈ S
  · simp only [scaleMap, rootShift, logShift, hi, ite_true, Int.cast_natCast]
    field_simp
  · simp [scaleMap, rootShift, logShift, hi]

/-- The points whose image under the Kummer map `w ↦ (w i ^ N)_{i ∈ S}` lies in the punctured
polydisc. -/
def kummerDomain (S : Finset ι) (ε : ℝ) (N : ℕ) : Set (ι → ℂ) :=
  kummerMap (kummerExponents S N) ⁻¹' puncturedPolydisc S ε

theorem isOpen_kummerDomain [Fintype ι] (S : Finset ι) (ε : ℝ) (N : ℕ) :
    IsOpen (kummerDomain S ε N) :=
  (isOpen_puncturedPolydisc S ε).preimage (continuous_kummerMap _)

theorem ne_zero_of_mem_kummerDomain {N : ℕ} (hN : N ≠ 0) {w : ι → ℂ}
    (hw : w ∈ kummerDomain S ε N) : ∀ i ∈ S, w i ≠ 0 := by
  intro i hi h
  have := hw.2 i hi
  simp [kummerMap, kummerExponents, hi, h, hN] at this

theorem expMap_mem_kummerDomain_iff (hε : 0 < ε) (N : ℕ) {x : ι → ℂ} :
    expMap S x ∈ kummerDomain S ε N ↔ scaleMap S N x ∈ logDomain S ε := by
  show kummerMap (kummerExponents S N) (expMap S x) ∈ puncturedPolydisc S ε ↔ _
  rw [mem_logDomain_iff hε, expMap_scaleMap]

theorem scaleMap_logMap_mem (hε : 0 < ε) {N : ℕ} (hN : N ≠ 0) {w : ι → ℂ}
    (hw : w ∈ kummerDomain S ε N) : scaleMap S N (logMap S w) ∈ logDomain S ε := by
  rw [← expMap_mem_kummerDomain_iff hε, expMap_logMap (ne_zero_of_mem_kummerDomain hN hw)]
  exact hw

end LogMaps

/-! ### Monodromy and the construction of the Kummer lifts -/

section Monodromy

variable [Fintype ι] {E : Type*} [TopologicalSpace E] {p : E → ι → ℂ} {S : Finset ι} {ε : ℝ}

/-- Let `N > 0`, let `w` lie in the Kummer domain, and let `g` be a continuous lift of
the Kummer map through `p` on that domain. For `e` near `g w`, the point
`g (kummerRoot S N w (p e))` equals `e` because both lie over `p e` in a neighbourhood
of `g w` where `p` is injective. -/
theorem eventually_kummerRoot_eq (hp : IsCoveringMapOn p (puncturedPolydisc S ε)) {N : ℕ}
    (hN0 : N ≠ 0) {g : (ι → ℂ) → E} (hg : ContinuousOn g (kummerDomain S ε N))
    (hpg : ∀ w ∈ kummerDomain S ε N, p (g w) = kummerMap (kummerExponents S N) w)
    {w : ι → ℂ} (hw : w ∈ kummerDomain S ε N) :
    ∀ᶠ e in 𝓝 (g w), g (kummerRoot S N w (p e)) = e := by
  have hw' := ne_zero_of_mem_kummerDomain hN0 hw
  have hgw : p (g w) ∈ puncturedPolydisc S ε := by rw [hpg w hw]; exact hw
  obtain ⟨φ, hφ, hpφ⟩ := hp.isLocalHomeomorphOn (g w) hgw
  have hpc : ContinuousAt p (g w) := by rw [hpφ]; exact φ.continuousAt hφ
  have hroot : ContinuousAt (kummerRoot S N w) (p (g w)) := by
    rw [hpg w hw]
    exact (eventually_differentiableAt_kummerRoot hw').self_of_nhds.continuousAt
  have hgc : ContinuousAt g (kummerRoot S N w (p (g w))) := by
    rw [hpg w hw, kummerRoot_kummerMap hw']
    exact hg.continuousAt ((isOpen_kummerDomain S ε N).mem_nhds hw)
  have hcomp : ContinuousAt (fun e => g (kummerRoot S N w (p e))) (g w) :=
    ContinuousAt.comp_of_eq hgc (hroot.comp hpc) rfl
  have hfix : g (kummerRoot S N w (p (g w))) = g w := by
    rw [hpg w hw, kummerRoot_kummerMap hw']
  have h1 : ∀ᶠ e in 𝓝 (g w), e ∈ φ.source := φ.open_source.mem_nhds hφ
  have h2 : ∀ᶠ e in 𝓝 (g w), g (kummerRoot S N w (p e)) ∈ φ.source := by
    refine hcomp.eventually_mem ?_
    show φ.source ∈ 𝓝 (g (kummerRoot S N w (p (g w))))
    rw [hfix]
    exact φ.open_source.mem_nhds hφ
  have h3 : ∀ᶠ e in 𝓝 (g w), p e ∈ puncturedPolydisc S ε :=
    hpc.eventually_mem ((isOpen_puncturedPolydisc S ε).mem_nhds hgw)
  filter_upwards [h1, h2, h3] with e he1 he2 he3
  have hk : kummerRoot S N w (p e) ∈ kummerDomain S ε N := by
    show kummerMap (kummerExponents S N) (kummerRoot S N w (p e)) ∈ puncturedPolydisc S ε
    rw [kummerMap_kummerRoot hN0 hw']
    exact he3
  apply φ.injOn he2 he1
  rw [← hpφ, hpg _ hk, kummerMap_kummerRoot hN0 hw']

/-- The base point of the logarithmic domain, as a point of the subtype. -/
def logBasePoint (S : Finset ι) (hε : 0 < ε) : logDomain S ε := ⟨logBase S ε, logBase_mem hε⟩

/-- The fibre of `p` over the image of the base point of the logarithmic domain. -/
def baseFibre (p : E → ι → ℂ) (S : Finset ι) (ε : ℝ) : Set E :=
  p ⁻¹' {expMap S (logBase S ε)}

/-- The lift through `expMap` of the logarithmic domain starting at a point of the base
fibre. -/
def logLift (hε : 0 < ε) (hp : IsCoveringMapOn p (puncturedPolydisc S ε))
    (α : baseFibre p S ε) : C(logDomain S ε, E) :=
  (existsUnique_lift hε hp (logBasePoint S hε) α.2).exists.choose

/-- Translation of the logarithmic domain by `2πi n`. -/
def logShiftOn (S : Finset ι) (ε : ℝ) (n : ι → ℤ) : C(logDomain S ε, logDomain S ε) :=
  ⟨fun x => ⟨logShift S n x.1, logShift_mem n x.2⟩,
    ((continuous_logShift S n).comp continuous_subtype_val).subtype_mk _⟩

omit [Fintype ι] in
theorem expMapOn_logShiftOn (n : ι → ℤ) (x : logDomain S ε) :
    expMapOn S ε (logShiftOn S ε n x) = expMapOn S ε x :=
  expMap_logShift S n x.1

variable (hε : 0 < ε) (hp : IsCoveringMapOn p (puncturedPolydisc S ε))

theorem logLift_base (α : baseFibre p S ε) : logLift hε hp α (logBasePoint S hε) = α :=
  (existsUnique_lift hε hp (logBasePoint S hε) α.2).exists.choose_spec.1

theorem comp_logLift (α : baseFibre p S ε) : p ∘ logLift hε hp α = expMapOn S ε :=
  (existsUnique_lift hε hp (logBasePoint S hε) α.2).exists.choose_spec.2

/-- The monodromy action of `n ∈ ℤ ^ ι` on the base fibre: the end point of the lift of the
path from the base point `x₀` of the logarithmic domain to `x₀ + 2πi n`. -/
def monodromy (n : ι → ℤ) (α : baseFibre p S ε) : baseFibre p S ε :=
  ⟨logLift hε hp α (logShiftOn S ε n (logBasePoint S hε)), by
    show p _ = _
    exact (congrFun (comp_logLift hε hp α) (logShiftOn S ε n (logBasePoint S hε))).trans
      (expMapOn_logShiftOn n _)⟩

theorem logLift_logShiftOn (n : ι → ℤ) (α : baseFibre p S ε) (x : logDomain S ε) :
    logLift hε hp α (logShiftOn S ε n x) = logLift hε hp (monodromy hε hp n α) x := by
  have h : (logLift hε hp α).comp (logShiftOn S ε n) = logLift hε hp (monodromy hε hp n α) := by
    refine lift_unique hε hp ?_ (comp_logLift hε hp _) (a := logBasePoint S hε) ?_
    · funext y
      exact (congrFun (comp_logLift hε hp α) (logShiftOn S ε n y)).trans
        (expMapOn_logShiftOn n y)
    · exact (logLift_base hε hp (monodromy hε hp n α)).symm
  exact DFunLike.congr_fun h x

theorem monodromy_add (n n' : ι → ℤ) (α : baseFibre p S ε) :
    monodromy hε hp (n + n') α = monodromy hε hp n' (monodromy hε hp n α) := by
  apply Subtype.ext
  have h : logShiftOn S ε (n + n') (logBasePoint S hε) =
      logShiftOn S ε n (logShiftOn S ε n' (logBasePoint S hε)) :=
    Subtype.ext (logShift_add S n n' _)
  show logLift hε hp α (logShiftOn S ε (n + n') (logBasePoint S hε)) = _
  rw [h, logLift_logShiftOn, logLift_logShiftOn, logLift_base]

theorem monodromy_zero (α : baseFibre p S ε) : monodromy hε hp 0 α = α := by
  apply Subtype.ext
  have h : logShiftOn S ε 0 (logBasePoint S hε) = logBasePoint S hε :=
    Subtype.ext (logShift_zero S _)
  show logLift hε hp α (logShiftOn S ε 0 (logBasePoint S hε)) = _
  rw [h, logLift_base]

/-- The monodromy action of `n` as a permutation of the base fibre. -/
def monodromyPerm (n : ι → ℤ) : Equiv.Perm (baseFibre p S ε) where
  toFun := monodromy hε hp n
  invFun := monodromy hε hp (-n)
  left_inv α := by
    show monodromy hε hp (-n) (monodromy hε hp n α) = α
    rw [← monodromy_add, add_neg_cancel, monodromy_zero]
  right_inv α := by
    show monodromy hε hp n (monodromy hε hp (-n) α) = α
    rw [← monodromy_add, neg_add_cancel, monodromy_zero]

theorem monodromyPerm_nsmul (k : ℕ) (n : ι → ℤ) :
    monodromyPerm hε hp (k • n) = monodromyPerm hε hp n ^ k := by
  induction k with
  | zero =>
    refine Equiv.ext fun α => ?_
    show monodromy hε hp ((0 : ℕ) • n) α = α
    rw [zero_smul, monodromy_zero]
  | succ k ih =>
    refine Equiv.ext fun α => ?_
    rw [pow_succ, Equiv.Perm.mul_apply, ← ih]
    show monodromy hε hp ((k + 1) • n) α = monodromy hε hp (k • n) (monodromy hε hp n α)
    rw [← monodromy_add, succ_nsmul, add_comm n]

/-- The monodromy of `N • n` is trivial for `N` the order of the permutation group of the base
fibre. -/
theorem monodromy_card_nsmul (n : ι → ℤ) (α : baseFibre p S ε) :
    monodromy hε hp (Nat.card (Equiv.Perm (baseFibre p S ε)) • n) α = α := by
  have h := monodromyPerm_nsmul hε hp (Nat.card (Equiv.Perm (baseFibre p S ε))) n
  rw [pow_card_eq_one'] at h
  exact DFunLike.congr_fun h α

open scoped Classical in
/-- The lift `logLift α`, extended by the constant `α` outside the logarithmic domain. -/
def logLiftExt (α : baseFibre p S ε) (x : ι → ℂ) : E :=
  if hx : x ∈ logDomain S ε then logLift hε hp α ⟨x, hx⟩ else α

theorem logLiftExt_of_mem (α : baseFibre p S ε) {x : ι → ℂ} (hx : x ∈ logDomain S ε) :
    logLiftExt hε hp α x = logLift hε hp α ⟨x, hx⟩ := by
  simp [logLiftExt, hx]

theorem continuousOn_logLiftExt (α : baseFibre p S ε) :
    ContinuousOn (logLiftExt hε hp α) (logDomain S ε) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : (logDomain S ε).domRestrict (logLiftExt hε hp α) = logLift hε hp α := by
    funext x
    exact logLiftExt_of_mem hε hp α x.2
  rw [this]
  exact (logLift hε hp α).continuous

theorem comp_logLiftExt (α : baseFibre p S ε) {x : ι → ℂ} (hx : x ∈ logDomain S ε) :
    p (logLiftExt hε hp α x) = expMap S x := by
  rw [logLiftExt_of_mem hε hp α hx]
  exact congrFun (comp_logLift hε hp α) ⟨x, hx⟩

theorem logLiftExt_logShift (n : ι → ℤ) (α : baseFibre p S ε) {x : ι → ℂ}
    (hx : x ∈ logDomain S ε) :
    logLiftExt hε hp α (logShift S n x) = logLiftExt hε hp (monodromy hε hp n α) x := by
  rw [logLiftExt_of_mem hε hp α (logShift_mem n hx), logLiftExt_of_mem hε hp _ hx]
  exact logLift_logShiftOn hε hp n α ⟨x, hx⟩

/-- The Kummer lift of `α`: `logLiftExt α` composed with `N` times the principal logarithm in
the coordinates indexed by `S`. -/
def kummerLift (N : ℕ) (α : baseFibre p S ε) (w : ι → ℂ) : E :=
  logLiftExt hε hp α (scaleMap S N (logMap S w))

section

variable {N : ℕ} (hN0 : N ≠ 0) (hN : ∀ (n : ι → ℤ) (α : baseFibre p S ε),
  monodromy hε hp (N • n) α = α)
include hN0 hN

omit hN0 in
theorem kummerLift_expMap (α : baseFibre p S ε) {y : ι → ℂ}
    (hy : scaleMap S N y ∈ logDomain S ε) :
    kummerLift hε hp N α (expMap S y) = logLiftExt hε hp α (scaleMap S N y) := by
  obtain ⟨n, hn⟩ := exists_logShift_of_expMap_eq (x := logMap S (expMap S y)) (y := y)
    (expMap_logMap (expMap_ne_zero S y))
  unfold kummerLift
  rw [hn, scaleMap_logShift, logLiftExt_logShift hε hp _ α hy, hN]

theorem continuousOn_kummerLift (α : baseFibre p S ε) :
    ContinuousOn (kummerLift hε hp N α) (kummerDomain S ε N) := by
  intro w₀ hw₀
  have hw₀' := ne_zero_of_mem_kummerDomain hN0 hw₀
  have heq : (fun w => logLiftExt hε hp α (scaleMap S N (logMapAt S w₀ w))) =ᶠ[𝓝 w₀]
      kummerLift hε hp N α := by
    filter_upwards [(isOpen_kummerDomain S ε N).mem_nhds hw₀] with w hw
    have h1 := expMap_logMapAt hw₀' (ne_zero_of_mem_kummerDomain hN0 hw)
    have h2 : scaleMap S N (logMapAt S w₀ w) ∈ logDomain S ε := by
      rw [← expMap_mem_kummerDomain_iff hε, h1]
      exact hw
    rw [← kummerLift_expMap hε hp hN α h2, h1]
  refine (ContinuousAt.congr ?_ heq).continuousWithinAt
  have h2 : scaleMap S N (logMapAt S w₀ w₀) ∈ logDomain S ε := by
    rw [← expMap_mem_kummerDomain_iff hε, expMap_logMapAt hw₀' hw₀']
    exact hw₀
  have hc : ContinuousAt (fun w => scaleMap S N (logMapAt S w₀ w)) w₀ :=
    ContinuousAt.comp (f := logMapAt S w₀) (x := w₀) (continuous_scaleMap S N).continuousAt
      (continuousAt_logMapAt hw₀')
  exact ContinuousAt.comp_of_eq ((continuousOn_logLiftExt hε hp α).continuousAt
    ((isOpen_logDomain S ε).mem_nhds h2)) hc rfl

theorem exists_kummerLift_eq {e : E} (he : p e ∈ puncturedPolydisc S ε) :
    ∃ α, ∃ w ∈ kummerDomain S ε N, kummerLift hε hp N α w = e := by
  obtain ⟨x, hx, hxe⟩ := exists_expMap_eq he
  obtain ⟨G, ⟨hGx, hG⟩, -⟩ := existsUnique_lift hε hp ⟨x, hx⟩ hxe.symm
  obtain ⟨α, hα⟩ : ∃ α : baseFibre p S ε, α.1 = G (logBasePoint S hε) :=
    ⟨⟨G (logBasePoint S hε), congrFun hG (logBasePoint S hε)⟩, rfl⟩
  have hGα : G = logLift hε hp α :=
    lift_unique hε hp hG (comp_logLift hε hp α) (a := logBasePoint S hε)
      (by rw [logLift_base, hα])
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN0
  obtain ⟨y, hy⟩ : ∃ y : ι → ℂ, scaleMap S N y = x := by
    refine ⟨fun i => if i ∈ S then x i / N else x i, funext fun i => ?_⟩
    by_cases hi : i ∈ S
    · simp only [scaleMap, hi, ite_true]
      field_simp
    · simp [scaleMap, hi]
  have hy' : scaleMap S N y ∈ logDomain S ε := by rw [hy]; exact hx
  refine ⟨α, expMap S y, (expMap_mem_kummerDomain_iff hε N).2 hy', ?_⟩
  rw [kummerLift_expMap hε hp hN α hy', hy, logLiftExt_of_mem hε hp α hx, ← hGα, hGx]

theorem kummerLift_rootsMul (α : baseFibre p S ε) (k : ι → ℕ) {w : ι → ℂ}
    (hw : w ∈ kummerDomain S ε N) :
    kummerLift hε hp N α (rootsMul (kummerExponents S N) k w) =
      kummerLift hε hp N (monodromy hε hp (fun i => (k i : ℤ)) α) w := by
  have hw' := ne_zero_of_mem_kummerDomain hN0 hw
  have hy := scaleMap_logMap_mem hε hN0 hw
  have hy2 : scaleMap S N (rootShift S N k (logMap S w)) ∈ logDomain S ε := by
    rw [scaleMap_rootShift S hN0]
    exact logShift_mem _ hy
  rw [← expMap_logMap hw', ← expMap_rootShift, kummerLift_expMap hε hp hN α hy2,
    kummerLift_expMap hε hp hN _ hy, scaleMap_rootShift S hN0,
    logLiftExt_logShift hε hp _ α hy]

omit hN in
theorem comp_kummerLift (α : baseFibre p S ε) {w : ι → ℂ} (hw : w ∈ kummerDomain S ε N) :
    p (kummerLift hε hp N α w) = kummerMap (kummerExponents S N) w := by
  unfold kummerLift
  rw [comp_logLiftExt hε hp α (scaleMap_logMap_mem hε hN0 hw), expMap_scaleMap,
    expMap_logMap (ne_zero_of_mem_kummerDomain hN0 hw)]

omit hN in
theorem eq_of_kummerLift_eq {α β : baseFibre p S ε} {w : ι → ℂ}
    (hw : w ∈ kummerDomain S ε N) (h : kummerLift hε hp N α w = kummerLift hε hp N β w) :
    α = β := by
  have hy := scaleMap_logMap_mem hε hN0 hw
  unfold kummerLift at h
  rw [logLiftExt_of_mem hε hp α hy, logLiftExt_of_mem hε hp β hy] at h
  have h' := DFunLike.congr_fun (lift_unique hε hp (comp_logLift hε hp α)
    (comp_logLift hε hp β) h) (logBasePoint S hε)
  rw [logLift_base, logLift_base] at h'
  exact Subtype.ext h'

end

end Monodromy

/-! ### Kummer lifts -/

section KummerLifts

variable {E : Type*} [TopologicalSpace E]

/-- Kummer lifts of a covering `p` of the punctured polydisc `puncturedPolydisc S ε`: an integer
`N ≥ 1` and a finite family of continuous sections `lift α` of `p` over the Kummer map
`w ↦ (w i ^ N)_{i ∈ S}` on `kummerDomain S ε N`, permuted by the roots of unity, with pairwise
distinct values, which together reach every point of `E` over the punctured polydisc, and which
are inverted near each value by the local inverses `kummerRoot` of the Kummer map. -/
structure KummerLifts (p : E → ι → ℂ) (S : Finset ι) (ε : ℝ) where
  /-- The ramification index. -/
  N : ℕ
  N_pos : 0 < N
  /-- The index set of the lifts. -/
  A : Set E
  finite_A : A.Finite
  /-- The lifts. -/
  lift : A → (ι → ℂ) → E
  /-- The action of the roots of unity on the index set. -/
  act : (ι → ℕ) → A → A
  continuousOn_lift : ∀ α, ContinuousOn (lift α) (kummerDomain S ε N)
  map_lift : ∀ α, ∀ w ∈ kummerDomain S ε N, p (lift α w) = kummerMap (kummerExponents S N) w
  exists_lift_eq : ∀ e, p e ∈ puncturedPolydisc S ε →
    ∃ α, ∃ w ∈ kummerDomain S ε N, lift α w = e
  lift_rootsMul : ∀ α k, ∀ w ∈ kummerDomain S ε N,
    lift α (rootsMul (kummerExponents S N) k w) = lift (act k α) w
  eq_of_lift_eq : ∀ α β, ∀ w ∈ kummerDomain S ε N, lift α w = lift β w → α = β
  eventually_lift_kummerRoot : ∀ α, ∀ w ∈ kummerDomain S ε N,
    ∀ᶠ e in 𝓝 (lift α w), lift α (kummerRoot S N w (p e)) = e

/-- A covering map with finite fibres over the punctured polydisc has Kummer lifts. -/
theorem nonempty_kummerLifts [Fintype ι] {p : E → ι → ℂ} {S : Finset ι} {ε : ℝ} (hε : 0 < ε)
    (hp : IsCoveringMapOn p (puncturedPolydisc S ε)) (hfin : ∀ z, (p ⁻¹' {z}).Finite) :
    Nonempty (KummerLifts p S ε) := by
  have hA : (baseFibre p S ε).Finite := hfin _
  have : Finite (baseFibre p S ε) := hA.to_subtype
  obtain ⟨N, hN0, hN⟩ : ∃ N : ℕ, N ≠ 0 ∧
      ∀ (n : ι → ℤ) (α : baseFibre p S ε), monodromy hε hp (N • n) α = α :=
    ⟨_, Nat.card_pos.ne', monodromy_card_nsmul hε hp⟩
  exact ⟨{
    N := N
    N_pos := Nat.pos_of_ne_zero hN0
    A := baseFibre p S ε
    finite_A := hA
    lift := kummerLift hε hp N
    act := fun k => monodromy hε hp (fun i => (k i : ℤ))
    continuousOn_lift := continuousOn_kummerLift hε hp hN0 hN
    map_lift := fun α _ hw => comp_kummerLift hε hp hN0 α hw
    exists_lift_eq := fun _ he => exists_kummerLift_eq hε hp hN0 hN he
    lift_rootsMul := fun α k _ hw => kummerLift_rootsMul hε hp hN0 hN α k hw
    eq_of_lift_eq := fun _ _ _ hw h => eq_of_kummerLift_eq hε hp hN0 hw h
    eventually_lift_kummerRoot := fun α _ hw =>
      eventually_kummerRoot_eq hp hN0 (continuousOn_kummerLift hε hp hN0 hN α)
        (fun _ hw' => comp_kummerLift hε hp hN0 α hw') hw }⟩

end KummerLifts

end Langlands.Analysis.SeveralComplex
