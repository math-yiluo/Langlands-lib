import Langlands.Representation.NormalizedIntertwining.SliceLaurentCoordinates
import Langlands.Representation.RankinSelberg.NormalizedZetaEvaluation

/-! # Quotients of regular scalars on the active slice -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open Filter MeasureTheory Polynomial RankinSelberg

private theorem polynomial_eval_ne_zero_rightHalfPlane {q : ℕ} (hq : 1 < q)
    {P : ℂ[X]} (hP : P ≠ 0) :
    ∃ c : ℝ, ∀ s : ℂ, c < s.re → P.eval (spectralPoint q s) ≠ 0 := by
  let Z : Set ℂ := {z | P.IsRoot z ∧ z ≠ 0}
  have hZ : Z.Finite := (Polynomial.finite_setOfPred_isRoot hP).subset fun _ h => h.1
  have h0 : (0 : ℂ) ∈ Zᶜ := fun h => h.2 rfl
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hZ.isClosed.isOpen_compl.mem_nhds h0)
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have ht : Tendsto (fun t : ℝ => (q : ℝ) ^ (-t)) atTop (nhds 0) :=
    (tendsto_rpow_atBot_of_base_gt_one (q : ℝ) hq').comp tendsto_neg_atTop_atBot
  obtain ⟨c, hc⟩ := eventually_atTop.mp (ht.eventually_lt_const hε)
  refine ⟨c, fun s hs hroot => ?_⟩
  have hnear : spectralPoint q s ∈ Metric.ball 0 ε := by
    simpa only [Metric.mem_ball, dist_zero_right, spectralPoint,
      Complex.norm_natCast_cpow_of_pos (Nat.zero_lt_one.trans hq), Complex.neg_re] using hc s.re hs.le
  exact hball hnear ⟨hroot, spectralPoint_ne_zero_of_pos (Nat.zero_lt_one.trans hq) s⟩

universe uF

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

/-- The quotient of two nonzero regular functions in the active coordinate
has a rational representative with a nonvanishing value and denominator
on a right half-plane. -/
theorem exists_rational_regularRatio (a b : RegularFunction T Unit)
    (ha : ∃ t, regularEval T a t ≠ 0) (hb : ∃ t, regularEval T b t ≠ 0) :
    ∃ C : RatFunc ℂ, ∃ c : ℝ, ∀ s : ℂ, c < s.re →
      let x := spectralPoint T.residueCardinality s
      C.denom.eval x ≠ 0 ∧ RatFunc.eval (RingHom.id ℂ) x C ≠ 0 ∧
      RatFunc.eval (RingHom.id ℂ) x C = regularEval T a (fun _ => s) / regularEval T b (fun _ => s) := by
  let := T.topology
  obtain ⟨i, A, hA⟩ := exists_slicePolynomial T a
  obtain ⟨j, B, hB⟩ := exists_slicePolynomial T b
  let q := T.residueCardinality
  have hq : 1 < q := T.residueCardinality_gt_one
  have hAe (s : ℂ) : A.eval (spectralPoint q s) =
      regularEval T a (fun _ => s) * (spectralPoint q s) ^ i := by
    simpa only [regularEval, coe_sliceCharacterCoordinate_parameterPoint] using
      hA (parameterPoint T (fun _ => s))
  have hBe (s : ℂ) : B.eval (spectralPoint q s) =
      regularEval T b (fun _ => s) * (spectralPoint q s) ^ j := by
    simpa only [regularEval, coe_sliceCharacterCoordinate_parameterPoint] using
      hB (parameterPoint T (fun _ => s))
  have hA₀ : A ≠ 0 := by
    obtain ⟨t, ht⟩ := ha
    intro h
    have he := hA (parameterPoint T t)
    rw [h, Polynomial.eval_zero] at he
    exact mul_ne_zero ht (pow_ne_zero _ (sliceCharacterCoordinate T (parameterPoint T t)).ne_zero)
      he.symm
  have hB₀ : B ≠ 0 := by
    obtain ⟨t, ht⟩ := hb
    intro h
    have he := hB (parameterPoint T t)
    rw [h, Polynomial.eval_zero] at he
    exact mul_ne_zero ht (pow_ne_zero _ (sliceCharacterCoordinate T (parameterPoint T t)).ne_zero)
      he.symm
  let P := A * Polynomial.X ^ j
  let Q := B * Polynomial.X ^ i
  have hP : P ≠ 0 := mul_ne_zero hA₀ (pow_ne_zero _ Polynomial.X_ne_zero)
  have hQ : Q ≠ 0 := mul_ne_zero hB₀ (pow_ne_zero _ Polynomial.X_ne_zero)
  let C : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) P / algebraMap ℂ[X] (RatFunc ℂ) Q
  have hden : C.denom ∣ Q := RatFunc.denom_div_dvd _ _
  obtain ⟨cP, hcP⟩ := polynomial_eval_ne_zero_rightHalfPlane hq hP
  obtain ⟨cQ, hcQ⟩ := polynomial_eval_ne_zero_rightHalfPlane hq hQ
  refine ⟨C, max cP cQ, fun s hs => ?_⟩
  let x := spectralPoint q s
  have hPx : P.eval x ≠ 0 := hcP s ((le_max_left _ _).trans_lt hs)
  have hQx : Q.eval x ≠ 0 := hcQ s ((le_max_right _ _).trans_lt hs)
  have hdenx : C.denom.eval x ≠ 0 := by
    intro h
    obtain ⟨R, hR⟩ := hden
    apply hQx
    rw [hR, Polynomial.eval_mul, h, zero_mul]
  have hmul : C * algebraMap ℂ[X] (RatFunc ℂ) Q = algebraMap ℂ[X] (RatFunc ℂ) P :=
    div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero hQ)
  have hval : RatFunc.eval (RingHom.id ℂ) x C = P.eval x / Q.eval x := by
    apply (eq_div_iff hQx).mpr
    have h := congrArg (RatFunc.eval (RingHom.id ℂ) x) hmul
    have hd₁ : Polynomial.eval₂ (RingHom.id ℂ) x C.denom ≠ 0 := by simpa using hdenx
    have hd₂ : Polynomial.eval₂ (RingHom.id ℂ) x (algebraMap ℂ[X] (RatFunc ℂ) Q).denom ≠ 0 := by simp
    rw [RatFunc.eval_mul (f := RingHom.id ℂ) (a := x) hd₁ hd₂] at h
    simpa only [RatFunc.eval_algebraMap, Polynomial.eval₂_id, Algebra.algebraMap_self_apply] using h
  refine ⟨hdenx, fun h => div_ne_zero hPx hQx (hval.symm.trans h), ?_⟩
  have hx : x ≠ 0 := spectralPoint_ne_zero_of_pos (Nat.zero_lt_one.trans hq) s
  have hPe : P.eval x = regularEval T a (fun _ => s) * x ^ (i + j) := by
    change (A * Polynomial.X ^ j).eval x = _
    have he : A.eval x = regularEval T a (fun _ => s) * x ^ i := hAe s
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, he, pow_add, mul_assoc]
  have hQe : Q.eval x = regularEval T b (fun _ => s) * x ^ (i + j) := by
    change (B * Polynomial.X ^ i).eval x = _
    have he : B.eval x = regularEval T b (fun _ => s) * x ^ j := hBe s
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, he, Nat.add_comm i j,
      pow_add, mul_assoc]
  rw [hval, hPe, hQe, mul_div_mul_right _ _ (pow_ne_zero _ hx)]

end Langlands.NormalizedIntertwining
