import Langlands.Endoscopy.Data.StandardOutKernel.DiagonalZariski
import Langlands.Representation.Jacquet.CoprimeBlockConjugation
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # Replacing a semisimple element by an elliptic one with the same centralizer -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Data.StandardOutKernel

open Matrix

/-- A semisimple invertible complex matrix is conjugate to an invertible diagonal matrix. -/
theorem exists_conj_diagonal_of_isSemisimple {n : ℕ} (s : Parameter.ComplexGL n)
    (hs : Module.End.IsSemisimple (Matrix.toLin' s.val)) :
    ∃ (Q : Parameter.ComplexGL n) (lam : Fin n → ℂˣ),
      s.val = Q.val * diagonal (fun i => (lam i : ℂ)) * Q⁻¹.val := by
  have hsep : (minpoly ℂ s.val).Separable := by
    rw [PerfectField.separable_iff_squarefree, ← Matrix.minpoly_toLin']
    exact hs.minpoly_squarefree
  obtain ⟨P, d, hd, -⟩ := Langlands.Jacquet.exists_conj_diagonal_of_splits s (minpoly ℂ s.val)
    (minpoly.ne_zero (Algebra.IsIntegral.isIntegral _)) (IsAlgClosed.splits _)
    (Polynomial.nodup_roots hsep) (minpoly.aeval ℂ s.val)
  refine ⟨P, d, ?_⟩
  have h2 : s = P * (P⁻¹ * s * P) * P⁻¹ := by group
  rw [hd] at h2
  calc s.val = (P * GeneralLinear.Iwasawa.diagonalUnits d * P⁻¹).val := by rw [← h2]
    _ = _ := by rw [Units.val_mul, Units.val_mul, GeneralLinear.Iwasawa.diagonalUnits_val]

/-! ## The elliptic part of a nonzero complex number -/

/-- The map `z ↦ (z / |z|) · |z| ^ (i ε)`, written as `z · exp ((-1 + i ε) log |z|)`. On `ℂˣ` it is
a homomorphism to the unit circle. -/
def ellipticPart (ε : ℝ) (z : ℂ) : ℂ :=
  z * Complex.exp ((-1 + ε * Complex.I) * (Real.log ‖z‖ : ℂ))

theorem ellipticPart_ne_zero (ε : ℝ) {z : ℂ} (hz : z ≠ 0) : ellipticPart ε z ≠ 0 :=
  mul_ne_zero hz (Complex.exp_ne_zero _)

theorem ellipticPart_mul (ε : ℝ) {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    ellipticPart ε (z * w) = ellipticPart ε z * ellipticPart ε w := by
  simp only [ellipticPart, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr hz) (norm_ne_zero_iff.mpr hw), Complex.ofReal_add, mul_add,
    Complex.exp_add]
  ring

theorem norm_ellipticPart (ε : ℝ) {z : ℂ} (hz : z ≠ 0) : ‖ellipticPart ε z‖ = 1 := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hre : ((-1 + ε * Complex.I) * (Real.log ‖z‖ : ℂ)).re = -Real.log ‖z‖ := by
    simp [Complex.mul_re]
  rw [ellipticPart, norm_mul, Complex.norm_exp, hre, Real.exp_neg, Real.exp_log hpos,
    mul_inv_cancel₀ hpos.ne']

/-- The elliptic part as a homomorphism `ℂˣ →* ℂˣ`. -/
def ellipticHom (ε : ℝ) : ℂˣ →* ℂˣ where
  toFun z := Units.mk0 (ellipticPart ε z) (ellipticPart_ne_zero ε z.ne_zero)
  map_one' := Units.ext (by simp [ellipticPart])
  map_mul' z w := Units.ext (ellipticPart_mul ε z.ne_zero w.ne_zero)

@[simp] theorem ellipticHom_val (ε : ℝ) (z : ℂˣ) :
    (ellipticHom ε z : ℂ) = ellipticPart ε z := rfl

/-- For `q ≠ 1` only countably many `ε` satisfy `ellipticHom ε q = 1`. -/
theorem countable_ellipticHom_eq_one {q : ℂˣ} (hq : q ≠ 1) :
    {ε : ℝ | ellipticHom ε q = 1}.Countable := by
  rcases Set.eq_empty_or_nonempty {ε : ℝ | ellipticHom ε q = 1} with h | ⟨ε₀, hε₀⟩
  · rw [h]
    exact Set.countable_empty
  set r := Real.log ‖(q : ℂ)‖ with hr_def
  have hval : ∀ ε, ellipticHom ε q = 1 →
      Complex.exp ((-1 + ε * Complex.I) * (r : ℂ)) = (q : ℂ)⁻¹ := by
    intro ε hε
    have h1 := congrArg Units.val hε
    rw [ellipticHom_val, Units.val_one, ellipticPart] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have hr : r ≠ 0 := by
    intro hr0
    have h1 := hval ε₀ hε₀
    rw [hr0, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h1
    exact hq (Units.ext (by rw [Units.val_one, ← inv_inv (q : ℂ), ← h1, inv_one]))
  refine (Set.countable_range fun k : ℤ => ε₀ + 2 * Real.pi * k / r).mono ?_
  intro ε hε
  have heq : Complex.exp ((-1 + ε * Complex.I) * (r : ℂ)) =
      Complex.exp ((-1 + ε₀ * Complex.I) * (r : ℂ)) := by
    rw [hval ε hε, hval ε₀ hε₀]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  refine ⟨k, ?_⟩
  have him : ε * r = ε₀ * r + 2 * Real.pi * k := by
    have h1 := congrArg Complex.im hk
    simp [Complex.mul_im, Complex.mul_re] at h1
    linarith
  field_simp
  linarith

/-- For finitely many nonzero complex numbers there is `ε` for which `ellipticHom ε` separates
them. -/
theorem exists_ellipticHom_injective {ι : Type*} [Finite ι] (lam : ι → ℂˣ) :
    ∃ ε : ℝ, ∀ i j, ellipticHom ε (lam i) = ellipticHom ε (lam j) → lam i = lam j := by
  let B : Set ℝ := ⋃ p : {p : ι × ι // lam p.1 ≠ lam p.2},
    {ε : ℝ | ellipticHom ε (lam p.1.1 / lam p.1.2) = 1}
  have hB : B.Countable := Set.countable_iUnion fun p =>
    countable_ellipticHom_eq_one (fun h => p.2 (div_eq_one.mp h))
  obtain ⟨ε, hε⟩ : ∃ ε, ε ∉ B := by
    by_contra h
    push Not at h
    exact Cardinal.not_countable_real (hB.mono fun x _ => h x)
  refine ⟨ε, fun i j hij => by_contra fun hne => hε (Set.mem_iUnion.mpr ⟨⟨(i, j), hne⟩, ?_⟩)⟩
  change ellipticHom ε (lam i / lam j) = 1
  rw [map_div, hij, div_self']

/-! ## Centralizers of conjugated diagonal matrices -/

private theorem commute_conj_iff {n : ℕ} (Q : Parameter.ComplexGL n)
    (D g : Matrix (Fin n) (Fin n) ℂ) :
    g * (Q.val * D * Q⁻¹.val) = Q.val * D * Q⁻¹.val * g ↔
      Q⁻¹.val * g * Q.val * D = D * (Q⁻¹.val * g * Q.val) := by
  have hQ : Q⁻¹.val * Q.val = 1 := Q.inv_mul
  have hQ' : Q.val * Q⁻¹.val = 1 := Q.mul_inv
  constructor
  · intro e
    calc Q⁻¹.val * g * Q.val * D = Q⁻¹.val * (g * (Q.val * D * Q⁻¹.val)) * Q.val := by
          simp only [Matrix.mul_assoc, hQ, Matrix.mul_one]
      _ = Q⁻¹.val * (Q.val * D * Q⁻¹.val * g) * Q.val := by rw [e]
      _ = D * (Q⁻¹.val * g * Q.val) := by simp only [← Matrix.mul_assoc, hQ, Matrix.one_mul]
  · intro e
    calc g * (Q.val * D * Q⁻¹.val) = Q.val * (Q⁻¹.val * g * Q.val * D) * Q⁻¹.val := by
          simp only [← Matrix.mul_assoc, hQ', Matrix.one_mul]
      _ = Q.val * (D * (Q⁻¹.val * g * Q.val)) * Q⁻¹.val := by rw [e]
      _ = Q.val * D * Q⁻¹.val * g := by simp only [Matrix.mul_assoc, hQ', Matrix.mul_one]

private theorem commute_diagonal_iff {n : ℕ} (h : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ) :
    h * diagonal d = diagonal d * h ↔ ∀ i j, d i ≠ d j → h i j = 0 := by
  rw [Matrix.ext_iff.symm]
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
  refine forall₂_congr fun i j => ⟨fun e hne => ?_, fun e => ?_⟩
  · have h0 : h i j * (d j - d i) = 0 := by rw [mul_sub, e]; ring
    rcases mul_eq_zero.mp h0 with h0 | h0
    · exact h0
    · exact absurd (sub_eq_zero.mp h0).symm hne
  · by_cases hd : d i = d j
    · rw [hd]; ring
    · rw [e hd]; ring

/-- Two conjugated diagonal matrices `Q diag(λ) Q⁻¹` and `Q diag(μ) Q⁻¹` with the same pattern of
equal entries have the same centralizer. -/
theorem commute_conj_diagonal_iff {n : ℕ} (Q : Parameter.ComplexGL n) {lam mu : Fin n → ℂ}
    (h : ∀ i j, lam i = lam j ↔ mu i = mu j) (g : Matrix (Fin n) (Fin n) ℂ) :
    g * (Q.val * diagonal lam * Q⁻¹.val) = Q.val * diagonal lam * Q⁻¹.val * g ↔
      g * (Q.val * diagonal mu * Q⁻¹.val) = Q.val * diagonal mu * Q⁻¹.val * g := by
  rw [commute_conj_iff, commute_conj_iff, commute_diagonal_iff, commute_diagonal_iff]
  exact forall₂_congr fun i j => imp_congr_left (not_congr (h i j))

/-! ## The elliptic replacement -/

/-- A semisimple element `s` of an algebraic matrix model `Ĝ` has an elliptic replacement: an
element `s' = Q diag(μ) Q⁻¹` of `Ĝ` with all `|μᵢ| = 1` and with the same centralizer as `s` in
`GL_n(ℂ)`. -/
theorem exists_elliptic_replacement {W : Type*} [Group W] {L : Generic.MatrixLGroup W}
    (hL : L.Algebraic) {s : Parameter.ComplexGL L.n} (hs : s ∈ L.dual)
    (hss : Module.End.IsSemisimple (Matrix.toLin' s.val)) :
    ∃ (Q : Parameter.ComplexGL L.n) (mu : Fin L.n → ℂˣ) (s' : Parameter.ComplexGL L.n),
      s' ∈ L.dual ∧ (∀ i, ‖(mu i : ℂ)‖ = 1) ∧
      s'.val = Q.val * diagonal (fun i => (mu i : ℂ)) * Q⁻¹.val ∧
      ∀ g : Parameter.ComplexGL L.n, s * g = g * s ↔ s' * g = g * s' := by
  obtain ⟨Q, lam, hsQ⟩ := exists_conj_diagonal_of_isSemisimple s hss
  obtain ⟨ε, hε⟩ := exists_ellipticHom_injective lam
  let mu : Fin L.n → ℂˣ := fun i => ellipticHom ε (lam i)
  obtain ⟨s', hs'⟩ : ∃ s' : Parameter.ComplexGL L.n,
      s' = Q * GeneralLinear.Iwasawa.diagonalUnits mu * Q⁻¹ := ⟨_, rfl⟩
  have hs'Q : s'.val = Q.val * diagonal (fun i => (mu i : ℂ)) * Q⁻¹.val := by
    simp only [hs', Units.val_mul, GeneralLinear.Iwasawa.diagonalUnits_val]
  have hpat : ∀ i j, (lam i : ℂ) = lam j ↔ (mu i : ℂ) = mu j := fun i j =>
    ⟨fun h => by simp only [mu, Units.ext h], fun h => by rw [hε i j (Units.ext h)]⟩
  refine ⟨Q, mu, s', ?_, fun i => norm_ellipticPart ε (lam i).ne_zero, hs'Q, fun g => ?_⟩
  · refine conj_diagonal_mem hL hs Q hsQ (fun α β hαβ => ?_) hs'Q
    have hu : ∏ i, lam i ^ α i = ∏ i, lam i ^ β i :=
      Units.ext (by simpa only [Units.coe_prod, Units.val_pow_eq_pow_val] using hαβ)
    have := congrArg (fun z => ((ellipticHom ε z : ℂˣ) : ℂ)) hu
    simpa only [map_prod, map_pow, Units.coe_prod, Units.val_pow_eq_pow_val] using this
  · have key := commute_conj_diagonal_iff Q hpat g.val
    rw [← hsQ, ← hs'Q] at key
    rw [Units.ext_iff, Units.ext_iff, Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul]
    exact ⟨fun h => (key.mp h.symm).symm, fun h => (key.mpr h.symm).symm⟩

end Langlands.Endoscopy.Data.StandardOutKernel
