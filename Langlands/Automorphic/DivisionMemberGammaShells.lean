import Langlands.Automorphic.DivisionMemberGammaTest
import Langlands.Representation.RankinSelberg.LaurentEvaluation

/-! # Zeta integrals on a local division algebra as sums over shells

Let `K` be a nonarchimedean local field with an absolute value `absF` normalized by
`absF a = q ^ log v(a)` for the integer-valued valuation `v` of `K`, and `D` a central division
algebra over `K` of reduced degree `n`. For `x ≠ 0` in `D` of order `d = ordD x`, the absolute
value of the regular norm is `absF (det (x ·)) = q ^ (-n d)`, so
`|ν(x)|^w = reducedNormPower absF n x w = q ^ (-d w)` (`reducedNormPower_eq`).

An integrable function `g` that vanishes at `0` and outside the shells `{x ≠ 0 | ordD x = m}`,
`m ∈ I`, for a finite set `I`, satisfies
`∫ g(x) X^(ordD x) dx = ∑_{m ∈ I} (∫_{shell K D m} g(x) dx) X^m` for every `X`
(`integral_shell_expansion`). With `X = q^(-s)` and `g = shellWeight q Φ f`, which absorbs the
shift and the factor `|ν(x)|^(-n)` of the multiplicative measure, the shifted Godement–Jacquet
zeta integral of `Φ f` is the Laurent polynomial in `q^(-s)` with these coefficients, provided
`shellWeight q Φ f` is integrable (`hasShiftedSimpleZetaValue_of_shells`). -/

noncomputable section

open MeasureTheory Topology ValuativeRel
open scoped TensorProduct

namespace Langlands.Automorphic.DivisionHeckeClass

open Langlands.HarmonicAnalysis Langlands.CentralDivision Langlands.RankinSelberg

universe u

variable {K D : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [DivisionRing D] [Algebra K D]
  [FiniteDimensional K D] [Algebra.IsCentral K D]

section Weight

/-- `absF a = q ^ log v(a)` for `a ≠ 0`, with `v` the `ℤᵐ⁰`-valued valuation of `K`: for `q` the
residue cardinality, `absF` is the normalized absolute value on `K ˣ`. -/
def IsNormalizedAbs (q : ℕ) (absF : K → ℝ) : Prop :=
  ∀ a : K, a ≠ 0 → absF a = (q : ℝ) ^
    (WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (valuation K a)))

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [FiniteDimensional K D] [Algebra.IsCentral K D] in
theorem det_mulLeft_eq_norm (x : D) :
    LinearMap.det (LinearMap.mulLeft K x) = Algebra.norm K x := by
  rw [Algebra.norm_apply]
  congr 1

theorem absF_det_mulLeft {q : ℕ} {absF : K → ℝ} (habs : IsNormalizedAbs q absF) {x : D}
    (hx : x ≠ 0) :
    absF (LinearMap.det (LinearMap.mulLeft K x)) =
      (q : ℝ) ^ (-((CentralSimple.reducedDegree K D : ℤ) * ordD K D x)) := by
  rw [det_mulLeft_eq_norm, habs _ (Algebra.norm_ne_zero_iff.mpr hx),
    ← localReducedNormIntValuation_pow, localReducedNormIntValuation_eq_exp hx,
    ← WithZero.exp_nsmul, WithZero.log_exp]
  congr 1
  simp

/-- `|ν(x)|^w = q^(-d w)` for `x ≠ 0` of order `d`. -/
theorem reducedNormPower_eq {q : ℕ} (hq : 0 < q) {absF : K → ℝ} (habs : IsNormalizedAbs q absF)
    {x : D} (hx : x ≠ 0) (w : ℂ) :
    reducedNormPower absF (CentralSimple.reducedDegree K D) x w =
      (q : ℂ) ^ (-(ordD K D x : ℂ) * w) := by
  have hn : (CentralSimple.reducedDegree K D : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (CentralSimple.reducedDegree_pos K D).ne'
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [reducedNormPower, absF_det_mulLeft habs hx]
  have hpos : (0 : ℝ) < (q : ℝ) ^ (-((CentralSimple.reducedDegree K D : ℤ) * ordD K D x)) :=
    zpow_pos hqpos _
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hpos.ne'),
    Complex.cpow_def_of_ne_zero hqC, ← Complex.ofReal_log hpos.le, Real.log_zpow,
    ← Complex.ofReal_natCast q, ← Complex.ofReal_log hqpos.le]
  congr 1
  push_cast
  field_simp

/-- The shifted weight separates into a fixed factor and a power of the spectral point. -/
theorem reducedNormPower_add_eq {q : ℕ} (hq : 0 < q) {absF : K → ℝ}
    (habs : IsNormalizedAbs q absF) {x : D} (hx : x ≠ 0) (s c : ℂ) :
    reducedNormPower absF (CentralSimple.reducedDegree K D) x (s + c) =
      (q : ℂ) ^ (-(ordD K D x : ℂ) * c) * spectralPoint q s ^ ordD K D x := by
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [reducedNormPower_eq hq habs hx, spectralPoint, ← Complex.cpow_int_mul, mul_add,
    Complex.cpow_add _ _ hqC, mul_comm]
  congr 2
  ring

end Weight

section Shells

variable [TopologicalSpace D] [IsModuleTopology K D] [MeasurableSpace D] [BorelSpace D]

theorem measurableSet_shell (m : ℤ) : MeasurableSet (shell K D m) :=
  (isOpen_shell m).measurableSet

/-- An integrable function supported on the shells of a finite set `I` of orders integrates
against `X ^ ordD` to the corresponding Laurent polynomial in `X`. -/
theorem integral_shell_expansion (μ : Measure D) {g : D → ℂ} (hg : Integrable g μ) (I : Finset ℤ)
    (hI : ∀ x, g x ≠ 0 → x ≠ 0 ∧ ordD K D x ∈ I) (X : ℂ) :
    Integrable (fun x => g x * X ^ ordD K D x) μ ∧
      ∫ x, g x * X ^ ordD K D x ∂μ = ∑ m ∈ I, (∫ x in shell K D m, g x ∂μ) * X ^ m := by
  classical
  have heq : (fun x => g x * X ^ ordD K D x) =
      fun x => ∑ m ∈ I, (shell K D m).indicator g x * X ^ m := by
    funext x
    by_cases hx : g x = 0
    · simp [Set.indicator_apply, hx]
    · obtain ⟨hx0, hxI⟩ := hI x hx
      symm
      rw [Finset.sum_eq_single (ordD K D x)]
      · rw [Set.indicator_of_mem (mem_shell.mpr ⟨hx0, rfl⟩)]
      · intro m _ hm
        rw [Set.indicator_of_notMem (fun h => hm (mem_shell.mp h).2.symm), zero_mul]
      · exact fun hn => (hn hxI).elim
  have hi (m : ℤ) : Integrable ((shell K D m).indicator g) μ :=
    hg.indicator (measurableSet_shell (K := K) m)
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact integrable_finsetSum I fun m _ => (hi m).mul_const _
  · rw [heq, integral_finsetSum I fun m _ => (hi m).mul_const _]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_mul_const, integral_indicator (measurableSet_shell (K := K) m)]

/-- The Laurent polynomial `∑_{m ∈ I} (∫_{shell K D m} h) T^m`. -/
def shellLaurent (μ : Measure D) (h : D → ℂ) (I : Finset ℤ) : LaurentCoefficients :=
  ∑ m ∈ I, LaurentPolynomial.C (∫ x in shell K D m, h x ∂μ) * LaurentPolynomial.T m

omit [TopologicalSpace D] [IsModuleTopology K D] [BorelSpace D] in
theorem laurentEval_shellLaurent (μ : Measure D) (h : D → ℂ) (I : Finset ℤ) (x : ℂˣ) :
    laurentEval x (shellLaurent (K := K) μ h I) =
      ∑ m ∈ I, (∫ y in shell K D m, h y ∂μ) * (x : ℂ) ^ m := by
  simp [shellLaurent, map_sum, laurentEval_C, laurentEval_T]

/-- The zeta-integral weight `Φ(x) f(x) q^(-ordD(x) c)` with the shift `c = (n - 1)/2 - n`. -/
def shellWeight (q : ℕ) (Φ f : D → ℂ) (x : D) : ℂ :=
  Φ x * f x * (q : ℂ) ^ (-(ordD K D x : ℂ) *
    (simpleZetaShift (CentralSimple.reducedDegree K D) - CentralSimple.reducedDegree K D))

/-- **The shifted zeta integral of a product supported on finitely many shells** is the Laurent
polynomial of its shell integrals. -/
theorem hasShiftedSimpleZetaValue_of_shells {q : ℕ} (hq : 0 < q) {absF : K → ℝ}
    (habs : IsNormalizedAbs q absF) (μ : Measure D) {Φ f : D → ℂ}
    (hint : Integrable (shellWeight (K := K) q Φ f) μ) (I : Finset ℤ)
    (hI : ∀ x, Φ x * f x ≠ 0 → x ≠ 0 ∧ ordD K D x ∈ I) :
    HasShiftedSimpleZetaValue q absF (CentralSimple.reducedDegree K D) μ Φ f
      (laurentToRatFunc (shellLaurent (K := K) μ (shellWeight (K := K) q Φ f) I)) := by
  set n := CentralSimple.reducedDegree K D
  have hI' : ∀ x, shellWeight (K := K) q Φ f x ≠ 0 → x ≠ 0 ∧ ordD K D x ∈ I := by
    intro x hx
    apply hI x
    intro h0
    apply hx
    simp only [shellWeight, h0, zero_mul]
  have hpt (s : ℂ) : simpleZetaIntegrand absF n Φ f (s + simpleZetaShift n) =
      fun x => shellWeight (K := K) q Φ f x * spectralPoint q s ^ ordD K D x := by
    funext x
    by_cases h0 : Φ x * f x = 0
    · simp only [simpleZetaIntegrand, shellWeight, h0, zero_mul]
    · have hx0 := (hI x h0).1
      simp only [simpleZetaIntegrand, shellWeight]
      rw [show s + simpleZetaShift n - (n : ℂ) = s + (simpleZetaShift n - n) by ring,
        reducedNormPower_add_eq hq habs hx0]
      ring
  refine ⟨⟨0, fun s _ => ?_⟩, 0, fun s _ => ?_⟩
  · rw [hpt s]
    exact (integral_shell_expansion μ hint I hI' _).1
  · obtain ⟨hd, he⟩ := laurentToRatFunc_regular_and_eval (spectralUnit hq s)
      (shellLaurent (K := K) μ (shellWeight (K := K) q Φ f) I)
    rw [coe_spectralUnit] at hd he
    refine ⟨hd, ?_⟩
    show simpleZetaIntegral absF n μ Φ f (s + simpleZetaShift n) = _
    rw [he, laurentEval_shellLaurent, coe_spectralUnit, simpleZetaIntegral, hpt s]
    exact (integral_shell_expansion μ hint I hI' _).2

end Shells

end Langlands.Automorphic.DivisionHeckeClass
