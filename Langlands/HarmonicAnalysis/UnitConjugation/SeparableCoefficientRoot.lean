import Langlands.BaseChange.RegularCyclicBasis
import Langlands.BaseChange.RegularOrbitParameters
import Langlands.HarmonicAnalysis.UnitConjugation.SeparableRootOrbit
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Instances.Matrix

/-! # Continuous roots in nearby companion algebras -/

noncomputable section

open Function Matrix Module Polynomial Set
open scoped Matrix.Norms.Operator RightActions

namespace Langlands.HarmonicAnalysis.UnitConjugation

universe u

private theorem exists_strictFDerivAt_aeval {F : Type u} [NontriviallyNormedField F]
    {R E : Type*} [NormedRing R] [NormedAlgebra F R]
    [NormedAddCommGroup E] [NormedSpace F E]
    {f : E → R} {D : E →L[F] R} {x : E} (hf : HasStrictFDerivAt f D x) (p : F[X]) :
    ∃ P : E →L[F] R, HasStrictFDerivAt (fun z => aeval (f z) p) P x ∧
      ∀ h, Commute (f x) (D h) → P h = aeval (f x) p.derivative * D h := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P, hP, hP'⟩ := hp
    obtain ⟨Q, hQ, hQ'⟩ := hq
    refine ⟨P + Q, by simpa only [map_add] using hP.fun_add hQ, fun h hc => ?_⟩
    simp only [_root_.add_apply, hP' h hc, hQ' h hc,
      map_add, add_mul]
  | monomial n a =>
    refine ⟨_, by simpa only [aeval_monomial, ← Algebra.smul_def] using
      (hf.fun_pow' n).fun_const_smul a, fun h hc => ?_⟩
    simp only [_root_.smul_apply, _root_.sum_apply,
      op_smul_eq_mul, smul_eq_mul, derivative_monomial, aeval_monomial]
    have hsum : (∑ i ∈ Finset.range n, f x ^ (n.pred - i) * D h * f x ^ i) =
        n • (f x ^ n.pred * D h) := by
      calc
        _ = ∑ _i ∈ Finset.range n, f x ^ n.pred * D h := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [mul_assoc, (hc.pow_left i).symm.eq, ← mul_assoc, ← pow_add,
            Nat.sub_add_cancel (Nat.le_pred_of_lt (Finset.mem_range.mp hi))]
        _ = _ := by rw [Finset.sum_const, Finset.card_range]
    rw [hsum, Algebra.smul_def, nsmul_eq_mul, map_mul, map_natCast, mul_assoc, mul_assoc, Nat.pred_eq_sub_one]

private def powerCombination {F : Type u} [Field F] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) (c : Fin n → F) : Matrix (Fin n) (Fin n) F :=
  ∑ i : Fin n, c i • M ^ (i : ℕ)

private theorem commute_powerCombination {F : Type u} [Field F] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) (c d : Fin n → F) :
    Commute (powerCombination M c) (powerCombination M d) := by
  unfold powerCombination
  refine Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ?_
  exact ((Commute.refl M).pow_pow _ _).smul_left _ |>.smul_right _

private theorem exists_strictFDerivAt_powerCombination {F : Type u} [NontriviallyNormedField F]
    {n : ℕ} (M : Matrix (Fin n) (Fin n) F) (c : Fin n → F) :
    ∃ D : (Matrix (Fin n) (Fin n) F × (Fin n → F)) →L[F] Matrix (Fin n) (Fin n) F,
      HasStrictFDerivAt (fun z => powerCombination z.1 z.2) D (M, c) ∧
      ∀ d, D (0, d) = powerCombination M d := by
  let Mat := Matrix (Fin n) (Fin n) F
  let V := Fin n → F
  let P := Mat × V
  let L : P →L[F] Mat := .fst F Mat V
  let C (i : Fin n) : P →L[F] F := (ContinuousLinearMap.proj i).comp (.snd F Mat V)
  let Q (i : Fin n) : P →L[F] Mat :=
    ∑ j ∈ Finset.range (i : ℕ), M ^ ((i : ℕ).pred - j) •> L <• M ^ j
  let D (i : Fin n) : P →L[F] Mat := c i • Q i + (C i).smulRight (M ^ (i : ℕ))
  have hD (i : Fin n) : HasStrictFDerivAt (fun z : P => z.2 i • z.1 ^ (i : ℕ)) (D i) (M, c) := by
    have hC := (C i).hasStrictFDerivAt (x := ((M, c) : P))
    have hL := L.hasStrictFDerivAt (x := ((M, c) : P))
    exact hC.fun_smul (hL.fun_pow' i)
  refine ⟨∑ i, D i, HasStrictFDerivAt.fun_sum fun i _ => hD i, fun d => ?_⟩
  simp [powerCombination, D, Q, C, L, _root_.sum_apply]

private theorem exists_continuous_matrix_root {F : Type u} [NontriviallyNormedField F]
    [CompleteSpace F] {n : ℕ} (p : F[X]) (hp : p.Separable)
    (M : Matrix (Fin n) (Fin n) F) (c v : Fin n → F) (hc : aeval (powerCombination M c) p = 0)
    (hv : ∀ d, powerCombination M d *ᵥ v = d) :
    ∃ U : Set (Matrix (Fin n) (Fin n) F), IsOpen U ∧ M ∈ U ∧
      ∃ s : Matrix (Fin n) (Fin n) F → (Fin n → F), ContinuousOn s U ∧ s M = c ∧
        ∀ N ∈ U, aeval (powerCombination N (s N)) p *ᵥ v = 0 := by
  let Mat := Matrix (Fin n) (Fin n) F
  let V := Fin n → F
  let : @CompleteSpace Mat
      (inferInstance : NormedAddCommGroup Mat).toMetricSpace.toPseudoMetricSpace.toUniformSpace :=
    FiniteDimensional.complete F Mat
  let : @CompleteSpace (Mat × V)
      (inferInstance : NormedAddCommGroup (Mat × V)).toMetricSpace.toPseudoMetricSpace.toUniformSpace :=
    FiniteDimensional.complete F (Mat × V)
  let L : Mat →L[F] V :=
    ({ toFun := fun A => A *ᵥ v
       map_add' := fun A B => add_mulVec A B v
       map_smul' := fun a A => smul_mulVec a A v } : Mat →ₗ[F] V).toContinuousLinearMap
  let f : Mat × V → V := fun z => aeval (powerCombination z.1 z.2) p *ᵥ v
  obtain ⟨D, hD, hD'⟩ := exists_strictFDerivAt_powerCombination M c
  obtain ⟨P, hP, hP'⟩ := exists_strictFDerivAt_aeval hD p
  have hF : HasStrictFDerivAt f (L.comp P) (M, c) := L.hasStrictFDerivAt.comp _ hP
  obtain ⟨g, hg⟩ := isUnit_aeval_derivative_of_separable hp hc
  let e := (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv
  have he (d : V) : (L.comp P ∘L ContinuousLinearMap.inr F Mat V) d = e d := by
    change P (0, d) *ᵥ v = e d
    have hd : Commute (powerCombination M c) (D (0, d)) :=
      (hD' d).symm ▸ commute_powerCombination M c d
    have hPd : P (0, d) = aeval (powerCombination M c) p.derivative * powerCombination M d :=
      (hP' (0, d) hd).trans (congrArg (_ * ·) (hD' d))
    rw [hPd, ← Matrix.mulVec_mulVec, hv, ← hg]
    rfl
  have hI : (L.comp P ∘L ContinuousLinearMap.inr F Mat V).IsInvertible := by
    have he' : L.comp P ∘L ContinuousLinearMap.inr F Mat V =
        (e.toContinuousLinearEquiv : V →L[F] V) := by
      ext d i
      exact congrFun (he d) i
    rw [he']
    exact ContinuousLinearMap.isInvertible_equiv
  let φ := hF.implicitFunctionDataOfProdDomain hI
  let chart := φ.toOpenPartialHomeomorph
  let k : Mat → V × Mat := fun N => (0, N)
  have hk : Continuous k := continuous_const.prodMk continuous_id
  have hM : k M = chart (M, c) := by
    change (0, M) = (f (M, c), M)
    simp [f, hc]
  have hbase : (M, c) ∈ chart.source := φ.pt_mem_toOpenPartialHomeomorph_source
  let U := k ⁻¹' chart.target
  let s : Mat → V := fun N => (chart.symm (k N)).2
  have hU : M ∈ U := by
    change k M ∈ chart.target
    rw [hM]
    exact chart.map_source hbase
  have hs : s M = c := by simp [s, hM, chart.left_inv hbase]
  refine ⟨U, chart.open_target.preimage hk, hU, s,
    (chart.continuousOn_symm.comp hk.continuousOn fun _ h => h).snd, hs, fun N hN => ?_⟩
  have h := chart.right_inv (show k N ∈ chart.target from hN)
  change (f (chart.symm (k N)), (chart.symm (k N)).1) = (0, N) at h
  have hfst := congrArg Prod.fst h
  have hsnd := congrArg Prod.snd h
  change aeval (powerCombination (chart.symm (k N)).1 (s N)) p *ᵥ v = 0 at hfst
  rw [show (chart.symm (k N)).1 = N from hsnd] at hfst
  exact hfst

open Langlands.BaseChange (charpolyActionMatrix polynomialOfCoefficients
  polynomialOfCoefficients_isMonicOfDegree)

private theorem exists_companion_basis {F : Type u} [Field F] {n : ℕ}
    (q : F[X]) (hq : q.Monic) (hn : q.natDegree = n) :
    ∃ b : Basis (Fin n) F (AdjoinRoot q),
      (∀ i, b i = AdjoinRoot.root q ^ (i : ℕ)) ∧
      Algebra.leftMulMatrix b (AdjoinRoot.root q) = charpolyActionMatrix n q := by
  subst n
  let b := AdjoinRoot.powerBasisAux' hq
  have hb (i : Fin q.natDegree) : b i = AdjoinRoot.root q ^ (i : ℕ) :=
    (AdjoinRoot.powerBasis' hq).basis_eq_pow i
  refine ⟨b, hb, ?_⟩
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, hb, ← pow_succ', ← AdjoinRoot.mk_X,
    ← (AdjoinRoot.mk q).map_pow]
  change (AdjoinRoot.powerBasisAux' hq).repr _ _ = _
  rw [AdjoinRoot.powerBasisAux'_repr_apply_to_fun, AdjoinRoot.modByMonicHom_mk]
  rfl

private theorem continuous_companion {F : Type u} [NontriviallyNormedField F] (n : ℕ) :
    Continuous fun b : Fin n → F => charpolyActionMatrix n (polynomialOfCoefficients b) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have hmod (b : Fin n → F) :
      charpolyActionMatrix n (polynomialOfCoefficients b) i j =
        if (j : ℕ) + 1 = n then -b i else ((X : F[X]) ^ ((j : ℕ) + 1)).coeff i := by
    let q := polynomialOfCoefficients b
    let r := ∑ k : Fin n, C (b k) * X ^ (k : ℕ)
    have hq := polynomialOfCoefficients_isMonicOfDegree b
    have hdeg : q.degree = n := (degree_eq_natDegree hq.monic.ne_zero).trans
      (congrArg (fun k : ℕ => (k : WithBot ℕ)) hq.natDegree_eq)
    change ((X ^ ((j : ℕ) + 1)) %ₘ q).coeff i = _
    split_ifs with hj
    · have hr : r %ₘ q = r := (modByMonic_eq_self_iff hq.monic).mpr
        (hdeg ▸ degree_sum_fin_lt b)
      have heq : (X : F[X]) ^ n = q - r := by simp [q, r, polynomialOfCoefficients]
      rw [hj, heq, sub_modByMonic, modByMonic_self hq.monic, hr, zero_sub, coeff_neg]
      simp [r, finsetSum_coeff, Fin.val_eq_val]
    · rw [(modByMonic_eq_self_iff hq.monic).mpr]
      rw [degree_X_pow, hdeg, Nat.cast_lt]
      have := j.isLt
      omega
  simp only [hmod]
  split_ifs
  · exact (continuous_apply i).neg
  · exact continuous_const

/-- The polynomial with the given coefficients below `n` and no higher terms. -/
def coefficientRootPolynomial {F : Type u} [Field F] {n : ℕ} (c : Fin n → F) : F[X] :=
  ∑ i : Fin n, C (c i) * X ^ (i : ℕ)

private theorem aeval_root_coefficientRootPolynomial {F : Type u} [Field F] {n : ℕ}
    {q : F[X]} {b : Basis (Fin n) F (AdjoinRoot q)}
    (hb : ∀ i, b i = AdjoinRoot.root q ^ (i : ℕ)) (c : Fin n → F) :
    aeval (AdjoinRoot.root q) (coefficientRootPolynomial c) = b.equivFun.symm c := by
  rw [b.equivFun_symm_apply]
  simp only [coefficientRootPolynomial, map_sum, map_mul, aeval_C, map_pow, aeval_X,
    ← Algebra.smul_def, hb]

/-- A root of a separable polynomial in a companion algebra extends to nearby coefficients. -/
def SeparableCoefficientRootStatement : Prop :=
  ∀ (F : Type u) [NontriviallyNormedField F] [CompleteSpace F] (n : ℕ), 0 < n →
    ∀ (p : F[X]), p.Separable → ∀ (b₀ : Fin n → F)
      (z : AdjoinRoot (polynomialOfCoefficients b₀)), aeval z p = 0 →
        ∃ U : Set (Fin n → F), IsOpen U ∧ b₀ ∈ U ∧ ∃ c : (Fin n → F) → (Fin n → F),
          ContinuousOn c U ∧
          aeval (AdjoinRoot.root (polynomialOfCoefficients b₀)) (coefficientRootPolynomial (c b₀)) = z ∧
          ∀ b ∈ U, aeval
            (aeval (AdjoinRoot.root (polynomialOfCoefficients b)) (coefficientRootPolynomial (c b))) p = 0

theorem separableCoefficientRoot : SeparableCoefficientRootStatement.{u} := by
  intro F _ _ n hn p hp b₀ z hz
  let q := fun b : Fin n → F => polynomialOfCoefficients b
  let M := fun b : Fin n → F => charpolyActionMatrix n (q b)
  let V := Fin n → F
  let v : V := Pi.single (⟨0, hn⟩ : Fin n) 1
  choose B hB hM using fun b : V => exists_companion_basis (q b)
    (polynomialOfCoefficients_isMonicOfDegree b).monic
    (polynomialOfCoefficients_isMonicOfDegree b).natDegree_eq
  have hv (b : V) : (B b).equivFun 1 = v := by
    have h1 : B b ⟨0, hn⟩ = 1 := (hB b _).trans (pow_zero _)
    rw [← h1]
    ext i
    rw [Basis.equivFun_self]
    by_cases hi : i = ⟨0, hn⟩ <;> simp [v, Pi.single, hi, eq_comm]
  have hcomb (b d : V) : powerCombination (M b) d =
      Algebra.leftMulMatrix (B b) ((B b).equivFun.symm d) := by
    rw [← aeval_root_coefficientRootPolynomial (hB b)]
    simp only [powerCombination, M, ← hM b, coefficientRootPolynomial, map_sum, map_mul,
      aeval_C, map_pow, aeval_X, ← Algebra.smul_def, map_smul]
  have hv' (b d : V) : powerCombination (M b) d *ᵥ v = d := by
    rw [hcomb, ← hv b]
    change (Algebra.leftMulMatrix (B b) ((B b).equivFun.symm d) *ᵥ (B b).repr 1) = d
    rw [Algebra.leftMulMatrix_mulVec_repr, mul_one]
    exact (B b).equivFun.apply_symm_apply d
  let d₀ := (B b₀).equivFun z
  have hd : aeval (powerCombination (M b₀) d₀) p = 0 := by
    rw [hcomb, show (B b₀).equivFun.symm d₀ = z from (B b₀).equivFun.symm_apply_apply z,
      aeval_algHom_apply (Algebra.leftMulMatrix (B b₀)) z p, hz, map_zero]
  obtain ⟨W, hW, hb₀, s, hs, hs₀, hroot⟩ :=
    exists_continuous_matrix_root p hp (M b₀) d₀ v hd (hv' b₀)
  have hcont : Continuous M := continuous_companion n
  refine ⟨M ⁻¹' W, hW.preimage hcont, hb₀, s ∘ M, hs.comp hcont.continuousOn (fun _ h => h), ?_, ?_⟩
  · change aeval (AdjoinRoot.root (q b₀)) (coefficientRootPolynomial (s (M b₀))) = z
    rw [hs₀, aeval_root_coefficientRootPolynomial (hB b₀)]
    exact (B b₀).equivFun.symm_apply_apply z
  · intro b hb
    have h := hroot (M b) hb
    rw [hcomb, aeval_algHom_apply (Algebra.leftMulMatrix (B b))
      ((B b).equivFun.symm (s (M b))) p, ← hv b] at h
    change Algebra.leftMulMatrix (B b) (aeval ((B b).equivFun.symm (s (M b))) p) *ᵥ
      (B b).repr 1 = 0 at h
    rw [Algebra.leftMulMatrix_mulVec_repr, mul_one] at h
    change aeval (aeval (AdjoinRoot.root (q b)) (coefficientRootPolynomial (s (M b)))) p = 0
    rw [aeval_root_coefficientRootPolynomial (hB b)]
    apply (B b).equivFun.injective
    exact h.trans (map_zero (B b).equivFun).symm

end Langlands.HarmonicAnalysis.UnitConjugation
