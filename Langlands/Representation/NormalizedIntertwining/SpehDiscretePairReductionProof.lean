import Langlands.Representation.NormalizedIntertwining.SpehDiscretePairInputs
import Langlands.Representation.NormalizedIntertwining.RestrictedCancellation
import Langlands.Representation.NormalizedIntertwining.PresentationCalculus
import Langlands.Representation.NormalizedIntertwining.PresentationUniqueness
import Langlands.Representation.NormalizedIntertwining.RegularEvalAnalytic
import Langlands.Representation.NormalizedIntertwining.Normalized
import Langlands.Representation.GodementJacquet.FunctionalEquationProducts
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

/-!
# Proof of the reduction of Mœglin–Waldspurger §I.6.2, Lemma (i)

The simplicity of the pole (`SpehDiscretePairSimplePoleStatement`) and the vanishing of the
residue (`SpehDiscretePairResidueStatement`) imply `SpehDiscretePairHolomorphyStatement`, by
strong induction on the length of the Speh block. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis Plancherel Plancherel.UnramifiedOperatorFamily
open scoped _root_.Topology

universe uF uV

section Polar

variable {m : ℕ}

/-- The linear polynomial `X_j - a X_i`. -/
def polarPolynomial (i j : Fin m) (a : ℂ) : MvPolynomial (Fin m) ℂ :=
  MvPolynomial.X j - MvPolynomial.C a * MvPolynomial.X i

theorem coeff_polarPolynomial_single {i j : Fin m} (hij : i ≠ j) (a : ℂ) :
    (polarPolynomial i j a).coeff (Finsupp.single j 1) = 1 := by
  classical
  have hne : (Finsupp.single i 1 : Fin m →₀ ℕ) ≠ Finsupp.single j 1 := by
    intro h
    exact hij ((Finsupp.single_left_inj one_ne_zero).mp h)
  rw [polarPolynomial, MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_X_same, MvPolynomial.coeff_X]
  simp [hne]

theorem irreducible_polarPolynomial {i j : Fin m} (hij : i ≠ j) (a : ℂ) :
    Irreducible (polarPolynomial i j a) := by
  classical
  apply MvPolynomial.irreducible_of_totalDegree_eq_one
  · apply le_antisymm
    · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · exact (MvPolynomial.totalDegree_X _).le
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add]
    · rw [Nat.one_le_iff_ne_zero]
      intro h
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h
      have hc := congrArg (fun P : MvPolynomial (Fin m) ℂ => P.coeff (Finsupp.single j 1)) h
      rw [coeff_polarPolynomial_single hij, MvPolynomial.coeff_C] at hc
      have h0 : (0 : Fin m →₀ ℕ) ≠ Finsupp.single j 1 := by
        intro h0
        exact one_ne_zero (Finsupp.single_eq_zero.mp h0.symm)
      simp [h0] at hc
  · intro x hx
    have h := hx (Finsupp.single j 1)
    rw [coeff_polarPolynomial_single hij] at h
    exact isUnit_of_dvd_one h

end Polar

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

section Spectral

variable (T : F.TopologicalData)

theorem log_residueCardinality_pos : 0 < Real.log (T.residueCardinality : ℝ) :=
  Real.log_pos (by exact_mod_cast T.residueCardinality_gt_one)

theorem spectralPoint_eq_exp (x : ℂ) :
    RankinSelberg.spectralPoint T.residueCardinality x =
      Complex.exp (-x * (Real.log (T.residueCardinality : ℝ) : ℂ)) := by
  have hq : (T.residueCardinality : ℂ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans T.residueCardinality_gt_one).ne'
  rw [RankinSelberg.spectralPoint, Complex.cpow_def_of_ne_zero hq,
    Complex.ofReal_log (Nat.cast_nonneg _), Complex.ofReal_natCast]
  congr 1
  ring

theorem eval_polarPolynomial {m : ℕ} (i j : Fin m) (c : ℂ) (t : Fin m → ℂ) :
    MvPolynomial.eval (parameterSpectral T t)
        (polarPolynomial i j (Complex.exp (c * (Real.log (T.residueCardinality : ℝ) : ℂ)))) =
      parameterSpectral T t j *
        (1 - RankinSelberg.spectralPoint T.residueCardinality ((t i - t j) - c)) := by
  have h : Complex.exp (-(t j) * (Real.log (T.residueCardinality : ℝ) : ℂ)) *
      Complex.exp (-((t i - t j) - c) * (Real.log (T.residueCardinality : ℝ) : ℂ)) =
      Complex.exp (c * (Real.log (T.residueCardinality : ℝ) : ℂ)) *
        Complex.exp (-(t i) * (Real.log (T.residueCardinality : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  simp only [polarPolynomial, MvPolynomial.eval_sub, MvPolynomial.eval_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, parameterSpectral, spectralPoint_eq_exp]
  rw [mul_sub, mul_one, h]

theorem regularEval_parameterRegularCoordinate_inv {m : ℕ} (j : Fin m) (t : Fin m → ℂ) :
    regularEval T (((parameterRegularCoordinate T j)⁻¹ : (RegularFunction T (Fin m))ˣ) :
      RegularFunction T (Fin m)) t = (parameterSpectral T t j)⁻¹ := by
  change (((parameterRegularCoordinate T j)⁻¹ : (RegularFunction T (Fin m))ˣ) :
    RegularFunction T (Fin m)).val (parameterPoint T t) = _
  rw [parameterRegularCoordinate_inv_val, coe_parameterCoordinate_parameterPoint]

/-- Near the hyperplane `x = 0`, the factor `1 - q^(-x)` vanishes only on it: on the set where
`‖x‖ < 2π / log q`. -/
theorem eq_of_spectralPoint_eq_one {x : ℂ}
    (hx : ‖x‖ < 2 * Real.pi / Real.log (T.residueCardinality : ℝ))
    (h : RankinSelberg.spectralPoint T.residueCardinality x = 1) : x = 0 := by
  have hLpos := log_residueCardinality_pos T
  rw [spectralPoint_eq_exp] at h
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
  have hL : (Real.log (T.residueCardinality : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hLpos.ne'
  by_cases hk0 : k = 0
  · rw [hk0, Int.cast_zero, zero_mul] at hk
    exact neg_eq_zero.mp ((mul_eq_zero.mp hk).resolve_right hL)
  · exfalso
    have h1 : ‖-x * (Real.log (T.residueCardinality : ℝ) : ℂ)‖ =
        ‖x‖ * Real.log (T.residueCardinality : ℝ) := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLpos]
    have h2 : ‖(k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)‖ = |(k : ℝ)| * (2 * Real.pi) := by
      rw [norm_mul, Complex.norm_intCast, norm_mul, Complex.norm_I, mul_one, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      norm_num
    have hnorm := congrArg norm hk
    rw [h1, h2] at hnorm
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hk0
    have hlt : ‖x‖ * Real.log (T.residueCardinality : ℝ) < 2 * Real.pi := by
      rwa [lt_div_iff₀ hLpos] at hx
    nlinarith [Real.pi_pos]

end Spectral

section Glue

variable {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}

theorem continuous_denAt {T : F.TopologicalData} {N : ℕ} {B B' : BlockShape N}
    {π : Blocks.{uF, uV} T B} {π' : Blocks.{uF, uV} T B'} {ι : Type} [Fintype ι]
    {θ : (ι → ℂ) → Fin B.length → ℂ} {θ' : (ι → ℂ) → Fin B'.length → ℂ}
    (P : RationalFamily π π' θ θ') : Continuous P.denAt :=
  continuousOn_univ.mp (analyticOnNhd_regularEval T P.den).continuousOn

/-- A rational family whose cross relation with a presentation of the normalized operator
holds at every parameter is again a presentation of the normalized operator. -/
theorem isNormalizedPresentation_of_cross_eq {N : ℕ} {B : BlockShape N}
    {σ : Equiv.Perm (Fin B.length)}
    {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
    {P R : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    (hP : IsNormalizedPresentation.{uF, uV} F ψ ν σ π P)
    (hcross : ∀ t, R.denAt t • P.num t = P.denAt t • R.num t) :
    IsNormalizedPresentation.{uF, uV} F ψ ν σ π R := by
  obtain ⟨L, e, U, hf, hU, hPU⟩ := hP
  refine ⟨L, e, U, hf, hU, ?_⟩
  have h1 : ∃ t, regularEval F.canonicalTopologicalData 1 t * R.denAt t ≠ 0 := by
    obtain ⟨t, ht⟩ := R.den_ne_zero
    exact ⟨t, by rw [regularEval_one, one_mul]; exact ht⟩
  have h2 : ∃ t, regularEval F.canonicalTopologicalData 1 t * U.denAt t ≠ 0 := by
    obtain ⟨t, ht⟩ := U.den_ne_zero
    exact ⟨t, by rw [regularEval_one, one_mul]; exact ht⟩
  let A := R.scale (normalizingNumeratorRegular F.canonicalTopologicalData σ L) 1 h1
  let C := U.scale (normalizingDenominatorRegular F.canonicalTopologicalData σ L e) 1 h2
  obtain ⟨t₀, ht₀⟩ := P.den_ne_zero
  have hAC := RationalFamily.cross_eq_of_eventually_cross_eq A C (t₀ := t₀) (by
    filter_upwards [(continuous_denAt P).continuousAt.eventually_ne ht₀] with t ht
    apply smul_right_injective _ ht
    simp only [A, C, RationalFamily.scale_denAt, RationalFamily.scale_num, regularEval_one,
      one_mul, regularEval_normalizingNumeratorRegular, regularEval_normalizingDenominatorRegular]
    calc P.denAt t • U.denAt t • normalizingNumerator F.canonicalTopologicalData σ L t • R.num t
        = (U.denAt t * normalizingNumerator F.canonicalTopologicalData σ L t) • (P.denAt t • R.num t) := by
          simp only [smul_smul]
          congr 1
          ring
      _ = (U.denAt t * normalizingNumerator F.canonicalTopologicalData σ L t) • (R.denAt t • P.num t) := by
          rw [hcross t]
      _ = R.denAt t • ((normalizingNumerator F.canonicalTopologicalData σ L t * U.denAt t) • P.num t) := by
          simp only [smul_smul]
          congr 1
          ring
      _ = R.denAt t • ((P.denAt t * normalizingDenominator F.canonicalTopologicalData σ L e t) • U.num t) := by
          rw [hPU t]
      _ = P.denAt t • R.denAt t • normalizingDenominator F.canonicalTopologicalData σ L e t • U.num t := by
          simp only [smul_smul]
          congr 1
          ring)
  intro t
  have h := hAC t
  simp only [A, C, RationalFamily.scale_denAt, RationalFamily.scale_num, regularEval_one,
    one_mul, regularEval_normalizingNumeratorRegular, regularEval_normalizingDenominatorRegular,
    smul_smul] at h
  rw [mul_comm (normalizingNumerator F.canonicalTopologicalData σ L t)]
  exact h

/-- Cancellation of a simple polar factor. Let `P₀` be a presentation of `N(σ, π, ·)` and `Q` a
rational family regular at `s` with `P₀.den · Q.num = Q.den · (1 - q^((s_i - s_j) - (s'_i - s'_j)))
· P₀.num`. If the numerator of `Q` vanishes at every point of the hyperplane
`s'_i - s'_j = s_i - s_j` where `Q` is regular, then `N(σ, π, ·)` is holomorphic at `s`. -/
theorem isNormalizedHolomorphicAt_of_simplePole_of_residue {N : ℕ} {B : BlockShape N}
    {σ : Equiv.Perm (Fin B.length)}
    {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
    {i j : Fin B.length} (hij : i ≠ j) {s : Fin B.length → ℂ}
    {P₀ Q : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    (hP₀ : IsNormalizedPresentation.{uF, uV} F ψ ν σ π P₀) (hQ : Q.IsRegularAt s)
    (hrel : ∀ s' : Fin B.length → ℂ, P₀.denAt s' • Q.num s' =
      (Q.denAt s' * (1 - RankinSelberg.spectralPoint
        F.canonicalTopologicalData.residueCardinality ((s' i - s' j) - (s i - s j)))) •
        P₀.num s')
    (hres : ∀ t, Q.IsRegularAt t → t i - t j = s i - s j → Q.num t = 0) :
    IsNormalizedHolomorphicAt F ψ ν σ π s := by
  classical
  let T := F.canonicalTopologicalData
  let := T.topology
  have hLpos : 0 < Real.log (T.residueCardinality : ℝ) := log_residueCardinality_pos T
  let c : ℂ := s i - s j
  let pol : MvPolynomial (Fin B.length) ℂ :=
    polarPolynomial i j (Complex.exp (c * (Real.log (T.residueCardinality : ℝ) : ℂ)))
  have hpol : Irreducible pol := irreducible_polarPolynomial hij _
  have hevalpol (t : Fin B.length → ℂ) : MvPolynomial.eval (parameterSpectral T t) pol =
      parameterSpectral T t j *
        (1 - RankinSelberg.spectralPoint T.residueCardinality ((t i - t j) - c)) :=
    eval_polarPolynomial T i j c t
  -- the open neighbourhood of `s` on which the polar factor vanishes only on the hyperplane
  let U : Set (Fin B.length → ℂ) := {t | Q.denAt t ≠ 0} ∩
    {t | ‖(t i - t j) - c‖ < 2 * Real.pi / Real.log (T.residueCardinality : ℝ)}
  have hU : IsOpen U :=
    (isOpen_ne_fun (continuous_denAt Q) continuous_const).inter
      (isOpen_lt (continuous_norm.comp
        (((continuous_apply i).sub (continuous_apply j)).sub continuous_const)) continuous_const)
  have hsU : s ∈ U := by
    refine ⟨hQ, ?_⟩
    show ‖(s i - s j) - (s i - s j)‖ < _
    rw [sub_self, norm_zero]
    exact div_pos (by positivity) hLpos
  have hpols : MvPolynomial.eval (parameterSpectral T s) pol = 0 := by
    rw [hevalpol]
    simp [c, RankinSelberg.spectralPoint]
  have hvan (t : Fin B.length → ℂ) (ht : t ∈ U)
      (hqt : MvPolynomial.eval (parameterSpectral T t) pol = 0) : Q.num t = 0 := by
    rw [hevalpol] at hqt
    have h1 : RankinSelberg.spectralPoint T.residueCardinality ((t i - t j) - c) = 1 :=
      (sub_eq_zero.mp ((mul_eq_zero.mp hqt).resolve_left (parameterSpectral_ne_zero t j))).symm
    exact hres t ht.1 (sub_eq_zero.mp (eq_of_spectralPoint_eq_one T ht.2 h1))
  have hqreg : ∃ t, regularEval T (parameterPolynomialEval T pol) t ≠ 0 := by
    let x : ℂ := ((Real.pi / Real.log (T.residueCardinality : ℝ) : ℝ) : ℂ)
    have hxpos : 0 < Real.pi / Real.log (T.residueCardinality : ℝ) := div_pos Real.pi_pos hLpos
    let t₁ : Fin B.length → ℂ := Function.update s i (s i + x)
    refine ⟨t₁, ?_⟩
    rw [regularEval_parameterPolynomialEval, hevalpol]
    refine mul_ne_zero (parameterSpectral_ne_zero _ _) (sub_ne_zero.mpr (Ne.symm ?_))
    intro h1
    have hx : (t₁ i - t₁ j) - c = x := by
      have hti : t₁ i = s i + x := Function.update_self _ _ _
      have htj : t₁ j = s j := Function.update_of_ne hij.symm _ _
      rw [hti, htj]
      show s i + x - s j - (s i - s j) = x
      ring
    rw [hx] at h1
    have hxn : ‖x‖ < 2 * Real.pi / Real.log (T.residueCardinality : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hxpos]
      exact (div_lt_div_iff_of_pos_right hLpos).mpr (by linarith [Real.pi_pos])
    have h0 := eq_of_spectralPoint_eq_one T hxn h1
    exact hxpos.ne' (Complex.ofReal_eq_zero.mp h0)
  -- the scalar tests of the numerator of `Q` are divisible by the polar polynomial
  obtain ⟨A', hA', hdivA⟩ := exists_polynomial_operator_quotient_of_parameter_tests T
    (parameterPolynomialEval T pol) hqreg (fun χ => Q.fixedNumerator χ.val)
    Q.fixedNumerator_polynomial (fun v ℓ => by
      obtain ⟨b, hb⟩ :=
        (isPolynomialOn_scalar_iff _).mp ((Q.fixedNumerator_polynomial v).linearMap ℓ)
      obtain ⟨a, ha⟩ := exists_regular_quotient_of_vanishing T hpol hU hsU hpols b
        (fun t ht hqt => by
          have hnum := hvan t ht hqt
          have hbt := hb ⟨parameterPoint T t, Set.mem_univ _⟩
          change ℓ (Q.fixedNumerator (parameterPoint T t) v) = b.val (parameterPoint T t) at hbt
          change b.val (parameterPoint T t) = 0
          rw [← hbt, Q.fixedNumerator_parameterPoint, hnum]
          simp)
      refine ⟨a, fun z => ?_⟩
      exact (congrArg (fun r : RegularFunction T (Fin B.length) => r.val z.val) ha).symm.trans
        (hb z).symm)
  let A : ParameterCharacter T (Fin B.length) →
      induced T B π 0 →ₗ[ℂ] induced T (permutedShape B σ) (permutedBlocks σ π) 0 :=
    fun χ => A' ⟨χ, Set.mem_univ _⟩
  have hA : IsPolynomialOperatorOn
      (Set.univ : Set (unramifiedCharacters (parameterNorms T (Fin B.length))))
      (fun χ => A χ.val) := hA'
  have hdiv (χ : ParameterCharacter T (Fin B.length)) :
      Q.fixedNumerator χ = (parameterPolynomialEval T pol).val χ • A χ :=
    hdivA ⟨χ, Set.mem_univ _⟩
  -- the family `Q` with denominator multiplied by the polar polynomial
  have hden₁ : ∃ t, regularEval T (parameterPolynomialEval T pol * Q.den) t ≠ 0 := by
    obtain ⟨t, ht1, ht2⟩ := (dense_regularEval_ne_zero T _ hqreg).inter_open_nonempty
      {t | Q.denAt t ≠ 0} (isOpen_ne_fun (continuous_denAt Q) continuous_const) ⟨s, hQ⟩
    exact ⟨t, by rw [regularEval_mul]; exact mul_ne_zero ht2 ht1⟩
  let Q₁ : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ) :=
    { Q with den := parameterPolynomialEval T pol * Q.den, den_ne_zero := hden₁ }
  obtain ⟨Q', -, hQ'num⟩ := Q₁.exists_quotient (fun _ => 0)
    (fun i k => if i = k then 1 else 0) (by intro t; funext i; simp)
    (fun _ => 0) (fun i k => if σ⁻¹ i = k then 1 else 0)
    (by intro t; funext i; simp [permutedParameter])
    (parameterPolynomialEval T pol) Q.den rfl A hA hdiv
  -- divide by the coordinate `q^(-s_j)` as well
  let Zinv : RegularFunction T (Fin B.length) :=
    (((parameterRegularCoordinate T j)⁻¹ : (RegularFunction T (Fin B.length))ˣ) :
      RegularFunction T (Fin B.length))
  have hZinv (t : Fin B.length → ℂ) : regularEval T Zinv t = (parameterSpectral T t j)⁻¹ :=
    regularEval_parameterRegularCoordinate_inv T j t
  have hRs' : regularEval T (Q.den * Zinv) s ≠ 0 := by
    rw [regularEval_mul, hZinv]
    exact mul_ne_zero hQ (inv_ne_zero (parameterSpectral_ne_zero s j))
  let R : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ) :=
    { Q' with den := Q.den * Zinv, den_ne_zero := ⟨s, hRs'⟩ }
  have hRden (t : Fin B.length → ℂ) : R.denAt t = Q.denAt t * (parameterSpectral T t j)⁻¹ := by
    change regularEval T (Q.den * Zinv) t = _
    rw [regularEval_mul, hZinv]
    rfl
  have hcross : ∀ t, R.denAt t • P₀.num t = P₀.denAt t • R.num t := by
    obtain ⟨t₀, ht₀⟩ := hqreg
    refine RationalFamily.cross_eq_of_eventually_cross_eq P₀ R (t₀ := t₀) ?_
    filter_upwards [(continuousOn_univ.mp (analyticOnNhd_regularEval T
      (parameterPolynomialEval T pol)).continuousOn).continuousAt.eventually_ne ht₀] with t ht
    rw [regularEval_parameterPolynomialEval, hevalpol] at ht
    have h1 := hrel t
    have hnum : Q.num t = regularEval T (parameterPolynomialEval T pol) t • Q'.num t := hQ'num t
    rw [hnum, regularEval_parameterPolynomialEval, hevalpol, smul_smul] at h1
    have hZt : parameterSpectral T t j ≠ 0 := parameterSpectral_ne_zero t j
    apply smul_right_injective _ ht
    change _ • (R.denAt t • P₀.num t) = _ • (P₀.denAt t • Q'.num t)
    rw [hRden, smul_smul, smul_smul]
    calc (parameterSpectral T t j *
          (1 - RankinSelberg.spectralPoint T.residueCardinality ((t i - t j) - c)) *
          (Q.denAt t * (parameterSpectral T t j)⁻¹)) • P₀.num t
        = (Q.denAt t *
          (1 - RankinSelberg.spectralPoint T.residueCardinality ((t i - t j) - c))) •
            P₀.num t := by
          congr 1
          field_simp
      _ = _ := h1.symm
      _ = _ := by
          congr 1
          ring
  exact ⟨R, isNormalizedPresentation_of_cross_eq hP₀ hcross, by
    change R.denAt s ≠ 0
    rw [hRden]
    exact mul_ne_zero hQ (inv_ne_zero (parameterSpectral_ne_zero s j))⟩

end Glue

/-- MW §I.6.2 (i), reduction: the simplicity of the pole and the vanishing of the residue imply
holomorphy, by strong induction on the length of the Speh block. -/
theorem spehDiscretePairReduction : SpehDiscretePairReductionStatement.{uF, uV} := by
  intro hpole hres p _ F ψ ν n n' hn hn' δ δ' hδ hδ' Δ hΔ ρ hρ hρu hhead Δ' hΔ' ρ' hρ' hρu'
    hhead' k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro J hJ hJ' s
  dsimp only
  intro hpt hre
  have hbelow : SpehDiscretePairHolomorphicBelow.{uF, uV} F ψ ν hn hn' δ δ' Δ Δ' ρ ρ' k := by
    intro j hj J₁ hJ₁ hJ₁' s₁ hpt₁
    exact ih j hj J₁ hJ₁ hJ₁' s₁ hpt₁.1 hpt₁.2
  have hpoint : IsSpehDiscretePairPoint.{uF, uV} F Δ Δ' ρ ρ' k s := ⟨hpt, hre⟩
  obtain ⟨P₀, Q, hP₀, hQ, hrel⟩ := hpole p F ψ ν n n' hn hn' δ δ' hδ hδ' Δ hΔ ρ hρ hρu hhead
    Δ' hΔ' ρ' hρ' hρu' hhead' k J hJ hJ' hbelow s hpoint
  refine isNormalizedHolomorphicAt_of_simplePole_of_residue (i := 0) (j := 1) (by exact (by decide : (0 : Fin 2) ≠ 1))
    hP₀ hQ hrel ?_
  intro t ht hts
  have hptt : IsSpehDiscretePairPoint.{uF, uV} F Δ Δ' ρ ρ' k t := by
    refine ⟨?_, ?_⟩
    · simpa only [hts] using hpt
    · have hre' := congrArg Complex.re hts
      simp only [Complex.sub_re] at hre'
      linarith
  have hrelt : ∀ s' : Fin 2 → ℂ, P₀.denAt s' • Q.num s' =
      (Q.denAt s' * (1 - RankinSelberg.spectralPoint
        F.canonicalTopologicalData.residueCardinality ((s' 0 - s' 1) - (t 0 - t 1)))) •
        P₀.num s' := by
    rw [hts]
    exact hrel
  have hv := hres p F ψ ν n n' hn hn' δ δ' hδ hδ' Δ hΔ ρ hρ hρu hhead Δ' hΔ' ρ' hρ' hρu' hhead'
    k J hJ hJ' hbelow t hptt P₀ Q hP₀ ht hrelt
  have hval : Q.num t = Q.denAt t • Q.value t := by
    rw [RationalFamily.value, smul_smul, mul_inv_cancel₀ ht, one_smul]
  rw [hval, hv, smul_zero]

end Langlands.NormalizedIntertwining
