import Langlands.Representation.RealReductive.UnitaryCartan.TorusSchurAnalysis
import Langlands.Representation.RankinSelberg.SymmetricAlternantBridge

/-!
# Weyl orthogonality of the Schur functions on the compact torus: proof

This file proves `TorusSchurOrthogonalityStatement ι n`
(`Langlands.RealReductive.torusSchurOrthogonality`): for families `λ`, `μ` of non-increasing
integral weights, `∫_{[0, 2π)^{ι × Fin n}} |V|² s_λ conj(s_μ) dθ` is
`(n!)^{|ι|} (2π)^{|ι| n}` if `λ = μ` and `0` otherwise.

The proof works block by block. For one block `i` (`z_a = e^{i θ_{i a}}`), the bialternant
formula `jacobiTrudi_mul_baseAlternant` (Macdonald, *Symmetric Functions and Hall
Polynomials*, I.(3.1)), evaluated on the circle and twisted by `(∏_a z_a)^{m_i}`, gives
`V_i s_{λ_i} = c · det(z_a^{(λ_i + δ)_b})` with a sign `c` depending only on `n`
(`exists_blockVandermonde_mul_blockSchur`). Expanding the two alternants by the Leibniz formula
writes the integrand as a finite sum of characters of the box; a character integrates to
`(2π)^{|ι| n}` if its frequency is zero and to `0` otherwise (`integral_box_character`). The
surviving pairs of permutations are counted in `sum_pairSign_delta`, using that two strictly
decreasing integer sequences with the same set of values are equal.
-/

namespace Langlands.RealReductive

open MeasureTheory Finset Equiv

noncomputable section

namespace TorusSchurOrthogonality

/-! ### Exponentials on the circle and on the period box -/

/-- Integer powers of points of the circle: `(e^{i x})^k = e^{i k x}`. -/
theorem circlePoint_zpow (x : ℝ) (k : ℤ) : circlePoint x ^ k = circlePoint (k * x) := by
  rw [circlePoint, circlePoint, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

/-- Natural powers of points of the circle: `(e^{i x})^k = e^{i k x}`. -/
theorem circlePoint_pow (x : ℝ) (k : ℕ) : circlePoint x ^ k = circlePoint (k * x) := by
  have h := circlePoint_zpow x k
  rw [zpow_natCast] at h
  rw [h]
  norm_cast

/-- `∫_0^{2π} e^{i k t} dt` is `2π` if `k = 0` and `0` otherwise. -/
theorem integral_circlePoint_Ico (k : ℤ) :
    ∫ t in Set.Ico 0 (2 * Real.pi), circlePoint (k * t) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  split_ifs with hk
  · subst hk
    simp [circlePoint]
  · have hc : (k : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hk) Complex.I_ne_zero
    have hfun : (fun t : ℝ => circlePoint (k * t)) =
        fun t : ℝ => Complex.exp ((k * Complex.I) * t) := by
      funext t
      simp only [circlePoint]
      push_cast
      ring_nf
    rw [hfun, integral_exp_mul_complex hc]
    have h1 : Complex.exp (k * Complex.I * (2 * (Real.pi : ℂ))) = 1 := by
      rw [← Complex.exp_int_mul_two_pi_mul_I k]
      congr 1
      ring
    simp [h1]

/-- The integral of the character `θ ↦ e^{i ⟨k, θ⟩}` over the period box `[0, 2π)^J` is the
product of the one-variable integrals: `(2π)^{|J|}` if `k = 0` and `0` otherwise. -/
theorem integral_box_character {J : Type*} [Fintype J] (k : J → ℤ) :
    ∫ θ in Set.pi Set.univ (fun _ : J => Set.Ico 0 (2 * Real.pi)),
        ∏ j, circlePoint (k j * θ j) =
      ∏ j, (if k j = 0 then (2 * Real.pi : ℂ) else 0) := by
  rw [volume_pi, Measure.restrict_pi_pi]
  rw [integral_fintype_prod_eq_prod (fun j (t : ℝ) => circlePoint (k j * t))]
  simp only [integral_circlePoint_Ico]

/-- A continuous function is integrable on the period box. -/
theorem integrableOn_box {J : Type*} [Fintype J] {f : (J → ℝ) → ℂ} (hf : Continuous f) :
    IntegrableOn f (Set.pi Set.univ (fun _ : J => Set.Ico 0 (2 * Real.pi))) :=
  (hf.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set
    (Set.pi_mono fun _ _ => Set.Ico_subset_Icc_self)

/-- `x ↦ e^{i x}` is continuous. -/
theorem continuous_circlePoint : Continuous circlePoint := by
  unfold circlePoint
  fun_prop

/-! ### One block: Vandermonde, Schur factor and alternant -/

/-- The Vandermonde factor `∏_{k<l} (z_k - z_l)` of one block, `z_a = e^{i x_a}`. -/
def blockVandermonde {n : ℕ} (x : Fin n → ℝ) : ℂ :=
  ∏ k : Fin n, ∏ l : Fin n, if k < l then circlePoint (x k) - circlePoint (x l) else 1

/-- The Schur factor `(∏_a z_a)^m s_{λ - m}(z)` of one block, `m` the last entry of `λ`. -/
def blockSchur {n : ℕ} (lam : Fin n → ℤ) (x : Fin n → ℝ) : ℂ :=
  (∏ a, circlePoint (x a)) ^ torusLastWeight lam *
    MvPolynomial.eval (fun a => circlePoint (x a))
      (Langlands.GeneralLinear.Spherical.jacobiTrudi ℂ fun a => lam a - torusLastWeight lam)

/-- The weight `λ + δ`, `δ_a = n - 1 - a`. -/
def shiftedWeight {n : ℕ} (lam : Fin n → ℤ) (a : Fin n) : ℤ := lam a + ((n : ℤ) - 1 - a)

/-- The alternant `det (e^{i α_b x_a})_{b, a}`. -/
def blockAlternant {n : ℕ} (α : Fin n → ℤ) (x : Fin n → ℝ) : ℂ :=
  Matrix.det (Matrix.of fun b a => circlePoint (α b * x a))

/-- For non-increasing `λ`, the weight `λ + δ` is strictly decreasing. -/
theorem strictAnti_shiftedWeight {n : ℕ} {lam : Fin n → ℤ} (h : Antitone lam) :
    StrictAnti (shiftedWeight lam) := by
  intro a b hab
  have h1 := h hab.le
  have h2 : (a : ℕ) < b := hab
  simp only [shiftedWeight]
  omega

/-- `λ + δ = μ + δ` if and only if `λ = μ`. -/
theorem shiftedWeight_inj {n : ℕ} {lam mu : Fin n → ℤ} :
    shiftedWeight lam = shiftedWeight mu ↔ lam = mu := by
  constructor
  · intro h
    funext a
    have := congrFun h a
    simp only [shiftedWeight] at this
    omega
  · rintro rfl
    rfl

/-- The sign `∏_{k<l} (-1)` comparing `blockVandermonde` with the determinant of Mathlib's
Vandermonde matrix. -/
def vandermondeSign (n : ℕ) : ℤ := ∏ k : Fin n, ∏ l : Fin n, if k < l then -1 else 1

/-- `vandermondeSign n` is a sign. -/
theorem vandermondeSign_mul_self (n : ℕ) : vandermondeSign n * vandermondeSign n = 1 := by
  rw [vandermondeSign, ← prod_mul_distrib]
  apply prod_eq_one
  intro k _
  rw [← prod_mul_distrib]
  apply prod_eq_one
  intro l _
  split_ifs <;> norm_num

/-- `∏_{k<l} (z_k - z_l) = vandermondeSign n · det(z_a^b)_{a,b}`. -/
theorem blockVandermonde_eq {n : ℕ} (x : Fin n → ℝ) :
    blockVandermonde x = vandermondeSign n *
      Matrix.det (Matrix.vandermonde fun a => circlePoint (x a)) := by
  rw [Matrix.det_vandermonde, blockVandermonde, vandermondeSign]
  push_cast
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro k _
  rw [← filter_lt_eq_Ioi, prod_filter, ← prod_mul_distrib]
  apply prod_congr rfl
  intro l _
  split_ifs <;> ring

/-- **The bialternant formula on the circle.** There is a sign `c`, depending only on `n`, such
that `V(z) (∏_a z_a)^m s_{λ - m}(z) = c · det(z_a^{(λ + δ)_b})` for every non-increasing `λ`
with last entry `m` and every `z = e^{i x}`. -/
theorem exists_blockVandermonde_mul_blockSchur (n : ℕ) :
    ∃ c : ℤ, c * c = 1 ∧ ∀ lam : Fin n → ℤ, Antitone lam → ∀ x : Fin n → ℝ,
      blockVandermonde x * blockSchur lam x = c * blockAlternant (shiftedWeight lam) x := by
  cases n with
  | zero =>
    refine ⟨1, by norm_num, fun lam _ x => ?_⟩
    simp [blockVandermonde, blockSchur, blockAlternant,
      Langlands.GeneralLinear.Spherical.jacobiTrudi]
  | succ m =>
    refine ⟨vandermondeSign (m + 1) * (Perm.sign (Fin.revPerm : Perm (Fin (m + 1))) : ℤ), ?_, ?_⟩
    · have h1 := vandermondeSign_mul_self (m + 1)
      have h2 : ((Perm.sign (Fin.revPerm : Perm (Fin (m + 1))) : ℤ)) *
          (Perm.sign (Fin.revPerm : Perm (Fin (m + 1))) : ℤ) = 1 := by
        rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
      calc _ = (vandermondeSign (m + 1) * vandermondeSign (m + 1)) *
              ((Perm.sign (Fin.revPerm : Perm (Fin (m + 1))) : ℤ) *
                (Perm.sign (Fin.revPerm : Perm (Fin (m + 1))) : ℤ)) := by ring
        _ = 1 := by rw [h1, h2, one_mul]
    · intro lam hlam x
      set z : Fin (m + 1) → ℂ := fun a => circlePoint (x a) with hz
      set r : ℤ := (Perm.sign (Fin.revPerm : Perm (Fin (m + 1))) : ℤ) with hr
      have hr2 : r * r = 1 := by
        rw [hr, ← Units.val_mul, Int.units_mul_self, Units.val_one]
      have hlast : torusLastWeight lam = lam (Fin.last m) := by
        rw [torusLastWeight, dite_eq_left_of_eq_true (eq_true m.succ_pos)]
        congr 1
      set ν : Fin (m + 1) → ℤ := fun a => lam a - torusLastWeight lam with hν
      have hν0 : ∀ a, 0 ≤ ν a := by
        intro a
        have := hlam (Fin.le_last a)
        simp only [hν, hlast]
        omega
      -- The bialternant identity, evaluated at `z`.
      have hbi := congrArg (MvPolynomial.eval z)
        (Langlands.GeneralLinear.Spherical.jacobiTrudi_mul_baseAlternant (R := ℂ) ν hν0)
      rw [map_mul, RingHom.map_det, RingHom.map_det] at hbi
      -- The base alternant is a row reversal of the transposed Vandermonde matrix.
      have hbase : (MvPolynomial.eval z).mapMatrix
          (Langlands.GeneralLinear.Spherical.alternantMatrix ℂ (0 : Fin (m + 1) → ℤ)) =
          (Matrix.vandermonde z).transpose.submatrix Fin.revPerm id := by
        rw [Langlands.GeneralLinear.Spherical.alternantMatrix_zero]
        ext i k
        simp [Matrix.vandermonde]
      rw [hbase, Matrix.det_permute, Matrix.det_transpose] at hbi
      -- The twisted alternant.
      have halt : (∏ a, z a) ^ torusLastWeight lam * Matrix.det ((MvPolynomial.eval z).mapMatrix
          (Langlands.GeneralLinear.Spherical.alternantMatrix ℂ ν)) =
          blockAlternant (shiftedWeight lam) x := by
        rw [← prod_zpow, ← Matrix.det_mul_row, blockAlternant]
        congr 1
        ext b a
        simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
          Langlands.GeneralLinear.Spherical.alternantMatrix, map_pow, MvPolynomial.eval_X, hz]
        rw [circlePoint_zpow, circlePoint_pow, ← circlePoint_add]
        congr 1
        have hb := b.isLt
        have h0 := hν0 b
        have hN : (((ν b - b + m).toNat : ℕ) : ℝ) = ((ν b - b + m : ℤ) : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (by omega)
        rw [hN]
        simp only [shiftedWeight, hν]
        push_cast
        ring
      rw [blockSchur, blockVandermonde_eq, ← halt, ← hbi]
      change _ * ((∏ a, z a) ^ torusLastWeight lam * MvPolynomial.eval z _) = _
      push_cast
      have hr2' : (r : ℂ) * r = 1 := by exact_mod_cast hr2
      rw [← hr] at *
      linear_combination
        -(vandermondeSign (m + 1) * Matrix.det (Matrix.vandermonde z) *
          ((∏ a, z a) ^ torusLastWeight lam) *
          MvPolynomial.eval z (Langlands.GeneralLinear.Spherical.jacobiTrudi ℂ ν)) * hr2'

/-! ### Expansion of the alternants and the orthogonality of one block -/

/-- The sign `sgn σ sgn τ` of a pair of permutations, in `ℂ`. -/
def pairSign {n : ℕ} (q : Perm (Fin n) × Perm (Fin n)) : ℂ :=
  ((Perm.sign q.1 : ℤ) : ℂ) * ((Perm.sign q.2 : ℤ) : ℂ)

/-- The Leibniz expansion of `A_α conj(A_β)` as a sum of characters over pairs of
permutations. -/
theorem blockAlternant_mul_conj {n : ℕ} (α β : Fin n → ℤ) (x : Fin n → ℝ) :
    blockAlternant α x * starRingEnd ℂ (blockAlternant β x) =
      ∑ q : Perm (Fin n) × Perm (Fin n),
        pairSign q * ∏ a, circlePoint (((α (q.1 a) - β (q.2 a) : ℤ) : ℝ) * x a) := by
  rw [blockAlternant, blockAlternant, Matrix.det_apply', Matrix.det_apply', map_sum,
    sum_mul_sum, ← univ_product_univ, sum_product]
  apply sum_congr rfl
  intro σ _
  apply sum_congr rfl
  intro τ _
  simp only [Matrix.of_apply, map_mul, map_prod, map_intCast, starRingEnd_apply,
    star_circlePoint, pairSign]
  rw [show ∀ a b c d : ℂ, a * b * (c * d) = a * c * (b * d) from fun _ _ _ _ => by ring,
    ← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro a _
  rw [← circlePoint_add]
  congr 1
  push_cast
  ring

/-- Two strictly decreasing weights with `α ∘ σ = β ∘ τ` are equal, and then `σ = τ`. -/
theorem forall_comp_sub_eq_zero_iff {n : ℕ} {α β : Fin n → ℤ} (hα : StrictAnti α)
    (hβ : StrictAnti β) (σ τ : Perm (Fin n)) :
    (∀ a, α (σ a) - β (τ a) = 0) ↔ α = β ∧ σ = τ := by
  constructor
  · intro h
    have hcomp : α ∘ σ = β ∘ τ := funext fun a => by
      have := h a
      simp only [Function.comp_apply]
      omega
    have hrange : Set.range α = Set.range β := by
      rw [← EquivLike.range_comp α σ, hcomp, EquivLike.range_comp]
    have hαβ : α = β := (hα.range_inj_of_wellFoundedGT hβ).1 hrange
    refine ⟨hαβ, ?_⟩
    subst hαβ
    ext a
    have := h a
    exact congrArg Fin.val (hα.injective (by omega))
  · rintro ⟨rfl, rfl⟩ a
    exact sub_self _

/-- A diagonal pair of permutations has sign product one. -/
theorem pairSign_diag {n : ℕ} (σ : Perm (Fin n)) : pairSign (σ, σ) = 1 := by
  rw [pairSign]
  have h : ((Perm.sign σ : ℤ)) * (Perm.sign σ : ℤ) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  exact_mod_cast h

/-- The orthogonality of the alternants of one block, after integration of the monomials. -/
theorem sum_pairSign_delta {n : ℕ} {α β : Fin n → ℤ} (hα : StrictAnti α) (hβ : StrictAnti β) :
    ∑ q : Perm (Fin n) × Perm (Fin n),
        pairSign q * ∏ a, (if α (q.1 a) - β (q.2 a) = 0 then (2 * Real.pi : ℂ) else 0) =
      if α = β then (Nat.factorial n : ℂ) * (2 * Real.pi : ℂ) ^ n else 0 := by
  simp only [Fintype.prod_ite_zero, prod_const, card_univ, Fintype.card_fin]
  simp only [forall_comp_sub_eq_zero_iff hα hβ]
  split_ifs with hαβ
  · simp only [hαβ, true_and, Fintype.sum_prod_type, mul_ite, mul_zero]
    simp only [sum_ite_eq, mem_univ, ite_true, pairSign_diag, one_mul, sum_const, card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  · simp [hαβ]

end TorusSchurOrthogonality

open TorusSchurOrthogonality

/-- **Weyl's orthogonality relations on the torus.** For families `λ`, `μ` of non-increasing
integral weights, `∫_{[0, 2π)^{ι × Fin n}} |V(θ)|² s_λ(θ) conj(s_μ(θ)) dθ` is
`(n!)^{|ι|} (2π)^{|ι| n}` if `λ = μ` and `0` otherwise. -/
theorem torusSchurOrthogonality (ι : Type*) [Fintype ι] (n : ℕ) :
    TorusSchurOrthogonalityStatement ι n := by
  classical
  intro lam mu hlam hmu
  obtain ⟨c, hc, hbi⟩ := exists_blockVandermonde_mul_blockSchur n
  have hc' : (c : ℂ) * c = 1 := by exact_mod_cast hc
  -- The frequencies of the pair `p i` of permutations in block `i`.
  let K : (ι → Perm (Fin n) × Perm (Fin n)) → ι × Fin n → ℤ := fun p j =>
    shiftedWeight (lam j.1) ((p j.1).1 j.2) - shiftedWeight (mu j.1) ((p j.1).2 j.2)
  have hpt : ∀ θ : TorusAngles ι n, ((‖vandermonde ι n θ‖ ^ 2 : ℝ) : ℂ) *
        torusSchurValue ι n lam θ * starRingEnd ℂ (torusSchurValue ι n mu θ) =
      ∑ p : ι → Perm (Fin n) × Perm (Fin n),
        (∏ i, pairSign (p i)) * ∏ j, circlePoint ((K p j : ℝ) * θ j) := by
    intro θ
    have hV : vandermonde ι n θ = ∏ i, blockVandermonde (fun a => θ (i, a)) := rfl
    have hS : ∀ ν : ι → Fin n → ℤ,
        torusSchurValue ι n ν θ = ∏ i, blockSchur (ν i) (fun a => θ (i, a)) := fun _ => rfl
    calc ((‖vandermonde ι n θ‖ ^ 2 : ℝ) : ℂ) *
          torusSchurValue ι n lam θ * starRingEnd ℂ (torusSchurValue ι n mu θ)
        = (vandermonde ι n θ * torusSchurValue ι n lam θ) *
            starRingEnd ℂ (vandermonde ι n θ * torusSchurValue ι n mu θ) := by
          rw [map_mul, Complex.ofReal_pow, ← Complex.mul_conj']
          ring
      _ = ∏ i, (blockVandermonde (fun a => θ (i, a)) * blockSchur (lam i) (fun a => θ (i, a))) *
            starRingEnd ℂ
              (blockVandermonde (fun a => θ (i, a)) * blockSchur (mu i) (fun a => θ (i, a))) := by
          rw [hV, hS, hS, ← prod_mul_distrib, ← prod_mul_distrib, map_prod, ← prod_mul_distrib]
      _ = ∏ i, blockAlternant (shiftedWeight (lam i)) (fun a => θ (i, a)) *
            starRingEnd ℂ (blockAlternant (shiftedWeight (mu i)) (fun a => θ (i, a))) := by
          apply prod_congr rfl
          intro i _
          rw [hbi _ (hlam i), hbi _ (hmu i), map_mul, map_intCast]
          linear_combination
            (blockAlternant (shiftedWeight (lam i)) (fun a => θ (i, a)) *
              starRingEnd ℂ (blockAlternant (shiftedWeight (mu i)) (fun a => θ (i, a)))) * hc'
      _ = ∏ i, ∑ q : Perm (Fin n) × Perm (Fin n), pairSign q *
            ∏ a, circlePoint (((shiftedWeight (lam i) (q.1 a) -
              shiftedWeight (mu i) (q.2 a) : ℤ) : ℝ) * θ (i, a)) := by
          simp only [blockAlternant_mul_conj]
      _ = ∑ p : ι → Perm (Fin n) × Perm (Fin n),
            (∏ i, pairSign (p i)) * ∏ j, circlePoint ((K p j : ℝ) * θ j) := by
          rw [prod_univ_sum, Fintype.piFinset_univ]
          apply sum_congr rfl
          intro p _
          rw [prod_mul_distrib, Fintype.prod_prod_type]
  simp_rw [hpt]
  rw [integral_finsetSum]
  swap
  · intro p _
    refine Integrable.const_mul ?_ _
    exact integrableOn_box (continuous_finsetProd _ fun j _ =>
      continuous_circlePoint.comp (continuous_const.mul (continuous_apply j)))
  simp only [integral_const_mul]
  have hbox : unitaryAngleBox ι n = Set.pi Set.univ (fun _ => Set.Ico 0 (2 * Real.pi)) := rfl
  rw [hbox]
  simp only [integral_box_character]
  -- Regroup the sum over the pairs of permutations block by block.
  have hreg : ∀ p : ι → Perm (Fin n) × Perm (Fin n),
      (∏ i, pairSign (p i)) * ∏ j, (if K p j = 0 then (2 * Real.pi : ℂ) else 0) =
        ∏ i, (pairSign (p i) * ∏ a, (if shiftedWeight (lam i) ((p i).1 a) -
          shiftedWeight (mu i) ((p i).2 a) = 0 then (2 * Real.pi : ℂ) else 0)) := by
    intro p
    rw [prod_mul_distrib, Fintype.prod_prod_type]
  simp only [hreg]
  rw [← Fintype.prod_sum (fun i (q : Perm (Fin n) × Perm (Fin n)) => pairSign q *
    ∏ a, (if shiftedWeight (lam i) (q.1 a) - shiftedWeight (mu i) (q.2 a) = 0 then
      (2 * Real.pi : ℂ) else 0))]
  have hblock : ∀ i, ∑ q : Perm (Fin n) × Perm (Fin n), pairSign q *
      ∏ a, (if shiftedWeight (lam i) (q.1 a) - shiftedWeight (mu i) (q.2 a) = 0 then
        (2 * Real.pi : ℂ) else 0) =
      if lam i = mu i then (Nat.factorial n : ℂ) * (2 * Real.pi : ℂ) ^ n else 0 := fun i => by
    rw [sum_pairSign_delta (strictAnti_shiftedWeight (hlam i)) (strictAnti_shiftedWeight (hmu i))]
    simp only [shiftedWeight_inj]
  simp only [hblock]
  rw [Fintype.prod_ite_zero, prod_const, card_univ]
  by_cases h : lam = mu
  · subst h
    rw [ite_eq_left (fun _ => rfl), ite_eq_left rfl, mul_pow, ← pow_mul, mul_comm n]
  · rw [ite_eq_right (fun h'' => h (funext h'')), ite_eq_right h]

end

end Langlands.RealReductive
