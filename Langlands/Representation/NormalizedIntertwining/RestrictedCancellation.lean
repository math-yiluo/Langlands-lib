import Langlands.Representation.NormalizedIntertwining.AffineQuotientPresentation

/-! # Cancellation of vanishing denominators of restricted presentations -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Plancherel Plancherel.UnramifiedOperatorFamily

universe uF uV

/-- A nonzero complex polynomial vanishing at a point has an irreducible factor vanishing
there. -/
theorem exists_irreducible_factor_eval_eq_zero {n : ℕ} {R : MvPolynomial (Fin n) ℂ}
    (hR : R ≠ 0) {z : Fin n → ℂ} (hz : MvPolynomial.eval z R = 0) :
    ∃ q : MvPolynomial (Fin n) ℂ, Irreducible q ∧ q ∣ R ∧ MvPolynomial.eval z q = 0 := by
  induction R using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd rfl hR
  | unit u hu => exact absurd hz (hu.map (MvPolynomial.eval z)).ne_zero
  | mul a i ha hi ih =>
    rw [map_mul] at hz
    rcases mul_eq_zero.mp hz with h | h
    · exact ⟨i, hi, dvd_mul_right i a, h⟩
    · obtain ⟨q, hq, hqa, hqz⟩ := ih ha h
      exact ⟨q, hq, hqa.mul_left i, hqz⟩

/-- An irreducible polynomial with a zero is not constant. -/
theorem totalDegree_pos_of_irreducible {n : ℕ} {q : MvPolynomial (Fin n) ℂ}
    (hq : Irreducible q) {z : Fin n → ℂ} (hz : MvPolynomial.eval z q = 0) :
    0 < q.totalDegree := by
  rcases Nat.eq_zero_or_pos q.totalDegree with h | h
  · exfalso
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h
    rw [h, MvPolynomial.eval_C] at hz
    exact hq.ne_zero (by rw [h, hz, map_zero])
  · exact h

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
  {N : ℕ} {B B' : BlockShape N} {π : Blocks.{uF, uV} T B} {π' : Blocks.{uF, uV} T B'}

theorem parameterSpectral_ne_zero {ι : Type} (t : ι → ℂ) (i : ι) :
    parameterSpectral T t i ≠ 0 :=
  Complex.exp_ne_zero _

/-- Cancellation of denominators for restricted families. Let `θ₀` be an affine map with
integer linear coefficients and complex constant terms, along which the parameter maps of the
family are also affine of this kind. If the restricted family has a presentation, and near `s` the
numerator of every restricted presentation vanishes wherever its denominator does, then the
restricted family is holomorphic at `s`. -/
theorem isHolomorphicAt_restricted_of_vanishing {ι : Type} [Fintype ι] {n : ℕ}
    {θ : (ι → ℂ) → Fin B.length → ℂ} {θ' : (ι → ℂ) → Fin B'.length → ℂ}
    (IsPresentation : RationalFamily π π' θ θ' → Prop)
    (θ₀ : (Fin n → ℂ) → ι → ℂ) (c₀ : ι → ℂ) (n₀ : ι → Fin n → ℤ)
    (hθ₀ : ∀ t, θ₀ t = fun i => c₀ i + ∑ k, (n₀ i k : ℂ) * t k)
    (c : Fin B.length → ℂ) (m : Fin B.length → Fin n → ℤ)
    (hθ : ∀ t, θ (θ₀ t) = fun i => c i + ∑ k, (m i k : ℂ) * t k)
    (c' : Fin B'.length → ℂ) (m' : Fin B'.length → Fin n → ℤ)
    (hθ' : ∀ t, θ' (θ₀ t) = fun i => c' i + ∑ k, (m' i k : ℂ) * t k)
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) {s : Fin n → ℂ} (hs : s ∈ U)
    (hex : ∃ Q, IsRestrictedPresentation IsPresentation θ₀ Q)
    (hvan : ∀ Q, IsRestrictedPresentation IsPresentation θ₀ Q →
      ∀ t ∈ U, Q.denAt t = 0 → Q.num t = 0) :
    IsHolomorphicAt (IsRestrictedPresentation IsPresentation θ₀) s := by
  classical
  let := T.topology
  suffices h : ∀ d : ℕ, ∀ Q, IsRestrictedPresentation IsPresentation θ₀ Q →
      ∀ (M : Fin n → ℕ) (R : MvPolynomial (Fin n) ℂ),
        (∀ χ, Q.den.val χ * ∏ i, (parameterCoordinate T χ i : ℂ) ^ M i =
          MvPolynomial.eval (fun i => (parameterCoordinate T χ i : ℂ)) R) →
        R.totalDegree = d → IsHolomorphicAt (IsRestrictedPresentation IsPresentation θ₀) s by
    obtain ⟨Q, hQ⟩ := hex
    obtain ⟨M, R, hR⟩ := exists_parameterPolynomial T Q.den
    exact h _ Q hQ M R hR rfl
  intro d
  refine Nat.strong_induction_on d ?_
  intro d ih Q hQ M R hR hdeg
  by_cases hreg : Q.IsRegularAt s
  · exact ⟨Q, hQ, hreg⟩
  have hden_s : Q.denAt s = 0 := by
    by_contra h
    exact hreg h
  have hprod (t : Fin n → ℂ) : ∏ i, parameterSpectral T t i ^ M i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (parameterSpectral_ne_zero t i)
  have hRval (t : Fin n → ℂ) : regularEval T Q.den t * ∏ i, parameterSpectral T t i ^ M i =
      MvPolynomial.eval (parameterSpectral T t) R := by
    have h := hR (parameterPoint T t)
    simp only [coe_parameterCoordinate_parameterPoint] at h
    exact h
  have hRs : MvPolynomial.eval (parameterSpectral T s) R = 0 := by
    rw [← hRval, show regularEval T Q.den s = 0 from hden_s, zero_mul]
  have hR0 : R ≠ 0 := by
    rintro rfl
    obtain ⟨t, ht⟩ := Q.den_ne_zero
    have h := hRval t
    rw [map_zero] at h
    exact mul_ne_zero ht (hprod t) h
  obtain ⟨q, hq, ⟨R', hR'⟩, hqs⟩ := exists_irreducible_factor_eval_eq_zero hR0 hRs
  obtain ⟨b₀, hb₀, hb₀R⟩ := exists_regular_quotient_of_dvd T Q.den M R q R' hR hR'
  have hqreg : ∃ t, regularEval T (parameterPolynomialEval T q) t ≠ 0 := by
    obtain ⟨t, ht⟩ := Q.den_ne_zero
    refine ⟨t, fun h0 => ht ?_⟩
    change Q.den.val (parameterPoint T t) = 0
    rw [hb₀]
    change regularEval T (parameterPolynomialEval T q) t * b₀.val (parameterPoint T t) = 0
    rw [h0, zero_mul]
  obtain ⟨A', hA', hdivA⟩ := exists_polynomial_operator_quotient_of_parameter_tests T
    (parameterPolynomialEval T q) hqreg (fun χ => Q.fixedNumerator χ.val)
    Q.fixedNumerator_polynomial (fun v ℓ => by
      obtain ⟨b, hb⟩ :=
        (isPolynomialOn_scalar_iff _).mp ((Q.fixedNumerator_polynomial v).linearMap ℓ)
      obtain ⟨a, ha⟩ := exists_regular_quotient_of_vanishing T hq hU hs hqs b (fun t ht hqt => by
        have hden_t : Q.denAt t = 0 := by
          have h := hRval t
          rw [hR', MvPolynomial.eval_mul, hqt, zero_mul] at h
          exact (mul_eq_zero.mp h).resolve_right (hprod t)
        have hnum := hvan Q hQ t ht hden_t
        have hbt := hb ⟨parameterPoint T t, Set.mem_univ _⟩
        change ℓ (Q.fixedNumerator (parameterPoint T t) v) = b.val (parameterPoint T t) at hbt
        change b.val (parameterPoint T t) = 0
        rw [← hbt, Q.fixedNumerator_parameterPoint, hnum]
        simp)
      refine ⟨a, fun z => ?_⟩
      exact (congrArg (fun r : RegularFunction T (Fin n) => r.val z.val) ha).symm.trans
        (hb z).symm)
  let A : ParameterCharacter T (Fin n) → induced T B π 0 →ₗ[ℂ] induced T B' π' 0 :=
    fun χ => A' ⟨χ, Set.mem_univ _⟩
  have hA : IsPolynomialOperatorOn
      (Set.univ : Set (unramifiedCharacters (parameterNorms T (Fin n)))) (fun χ => A χ.val) :=
    hA'
  have hdiv (χ : ParameterCharacter T (Fin n)) :
      Q.fixedNumerator χ = (parameterPolynomialEval T q).val χ • A χ :=
    hdivA ⟨χ, Set.mem_univ _⟩
  obtain ⟨Q', hQ'den, hQ'num⟩ := Q.exists_quotient c m hθ c' m' hθ' _ b₀ hb₀ A hA hdiv
  obtain ⟨P₀, hP₀, hres⟩ := hQ
  have hQ' : IsRestrictedPresentation IsPresentation θ₀ Q' :=
    ⟨P₀, hP₀, isRestrictionOf_of_smul θ₀ c₀ n₀ hθ₀ P₀ Q Q' hres _
      (by rw [hQ'den]; exact hb₀) hQ'num⟩
  have hR'0 : R' ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hR'
    exact hR0 hR'
  have hdeg' : R'.totalDegree < d := by
    rw [← hdeg, hR', MvPolynomial.totalDegree_mul_of_isDomain hq.ne_zero hR'0]
    have := totalDegree_pos_of_irreducible hq hqs
    omega
  exact ih _ hdeg' Q' hQ' M R' (by rw [hQ'den]; exact hb₀R) rfl

end Langlands.NormalizedIntertwining
