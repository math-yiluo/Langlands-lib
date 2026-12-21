import Langlands.Endoscopy.CoTempered.StarPacketFamily
import Langlands.Endoscopy.CoTempered.StandardBlockSum
import Langlands.Endoscopy.Parameter.BlockRealization
import Langlands.Endoscopy.Parameter.BlockGamma
import Langlands.Endoscopy.Parameter.WeilParity
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! # Segment blocks and their conjugate duals -/

noncomputable section

namespace Langlands.Endoscopy.Parameter
open Matrix

/-! ### Operations preserving simultaneous conjugacy -/

section SimConj
variable {X Y : Type*} {m n m' n' : Type*} [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n] [Fintype m'] [DecidableEq m'] [Fintype n'] [DecidableEq n']

omit [Fintype n] [DecidableEq n] in
/-- Simultaneous conjugacy is preserved by a change of the index set of the families. -/
theorem SimConj.comp {A : X → Matrix m m ℂ} {B : X → Matrix n n ℂ} (h : SimConj A B)
    (f : Y → X) : SimConj (fun y => A (f y)) (fun y => B (f y)) := by
  obtain ⟨e, P, hP⟩ := h
  exact ⟨e, P, fun y => hP (f y)⟩

omit [Fintype n] [DecidableEq n] in
/-- Simultaneous conjugacy is preserved by multiplication with a scalar function. -/
theorem SimConj.smul {A : X → Matrix m m ℂ} {B : X → Matrix n n ℂ} (h : SimConj A B)
    (χ : X → ℂ) : SimConj (fun t => χ t • A t) (fun t => χ t • B t) := by
  obtain ⟨e, P, hP⟩ := h
  refine ⟨e, P, fun t => ?_⟩
  have hr : reindex e e (χ t • B t) = χ t • reindex e e (B t) := by
    ext i j
    simp
  rw [hr, Matrix.smul_mul, Matrix.mul_smul, hP t]

omit [Fintype n] [DecidableEq n] in
/-- Simultaneous conjugacy is preserved by transposition. -/
theorem SimConj.transpose {A : X → Matrix m m ℂ} {B : X → Matrix n n ℂ} (h : SimConj A B) :
    SimConj (fun t => (A t)ᵀ) (fun t => (B t)ᵀ) := by
  obtain ⟨e, P, hP⟩ := h
  have h₁ : (P⁻¹ : (Matrix m m ℂ)ˣ).valᵀ * P.valᵀ = 1 := by
    rw [← transpose_mul, Units.mul_inv, transpose_one]
  have h₂ : P.valᵀ * (P⁻¹ : (Matrix m m ℂ)ˣ).valᵀ = 1 := by
    rw [← transpose_mul, Units.inv_mul, transpose_one]
  let Q : (Matrix m m ℂ)ˣ := ⟨(P⁻¹ : (Matrix m m ℂ)ˣ).valᵀ, P.valᵀ, h₁, h₂⟩
  refine ⟨e, Q, fun t => ?_⟩
  have hT : (A t)ᵀ * P.valᵀ = P.valᵀ * (reindex e e (B t))ᵀ := by
    rw [← transpose_mul, ← transpose_mul, hP t]
  have hr : reindex e e (B t)ᵀ = (reindex e e (B t))ᵀ := by
    ext i j
    simp
  change (P⁻¹ : (Matrix m m ℂ)ˣ).valᵀ * (A t)ᵀ =
    reindex e e (B t)ᵀ * (P⁻¹ : (Matrix m m ℂ)ˣ).valᵀ
  rw [hr]
  calc (P⁻¹ : (Matrix m m ℂ)ˣ).valᵀ * (A t)ᵀ
      = (P⁻¹ : (Matrix m m ℂ)ˣ).valᵀ * ((A t)ᵀ * P.valᵀ) * (P⁻¹ : (Matrix m m ℂ)ˣ).valᵀ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, h₂, Matrix.mul_one]
    _ = (reindex e e (B t))ᵀ * (P⁻¹ : (Matrix m m ℂ)ˣ).valᵀ := by
        rw [hT, ← Matrix.mul_assoc, h₁, Matrix.one_mul]

omit [Fintype m'] [DecidableEq m'] [Fintype n'] [DecidableEq n'] in
/-- Simultaneous conjugacy is preserved by Kronecker products. -/
theorem SimConj.kronecker {A : X → Matrix m m ℂ} {A' : X → Matrix m' m' ℂ}
    {B : X → Matrix n n ℂ} {B' : X → Matrix n' n' ℂ} (hA : SimConj A A') (hB : SimConj B B') :
    SimConj (fun t => kroneckerMap (· * ·) (A t) (B t))
      (fun t => kroneckerMap (· * ·) (A' t) (B' t)) := by
  obtain ⟨e, P, hP⟩ := hA
  obtain ⟨f, Q, hQ⟩ := hB
  let R : (Matrix (m × n) (m × n) ℂ)ˣ :=
    ⟨kroneckerMap (· * ·) P.val Q.val, kroneckerMap (· * ·) P.inv Q.inv,
      by rw [← mul_kronecker_mul, P.val_inv, Q.val_inv, one_kronecker_one],
      by rw [← mul_kronecker_mul, P.inv_val, Q.inv_val, one_kronecker_one]⟩
  refine ⟨e.prodCongr f, R, fun t => ?_⟩
  change kroneckerMap (· * ·) P.val Q.val * kroneckerMap (· * ·) (A t) (B t) =
    reindex (e.prodCongr f) (e.prodCongr f) (kroneckerMap (· * ·) (A' t) (B' t)) *
      kroneckerMap (· * ·) P.val Q.val
  rw [← mul_kronecker_mul, hP t, hQ t, ← kroneckerMap_reindex, mul_kronecker_mul]

end SimConj

/-! ### Self-duality of the symmetric powers of the standard representation of `SL₂` -/

namespace GlobalGL
open _root_.Polynomial

/-- The matrices of `Sym^(n-1)` in the monomial basis are multiplicative. -/
theorem arthurEntry_mul (n : ℕ+) (g h : SL₂) :
    Matrix.of (arthurEntry n (g * h)) = Matrix.of (arthurEntry n g) * Matrix.of (arthurEntry n h) := by
  ext i j
  have h₁ := congrArg (fun M : ComplexGL n => M.val i j) (map_mul (arthurHom n) g h)
  simp only [Units.val_mul, Matrix.mul_apply, arthurHom_apply] at h₁
  simpa [Matrix.mul_apply] using h₁

/-- The matrix of `Sym^(n-1)` at the identity is the identity matrix. -/
theorem arthurEntry_one_eq (n : ℕ+) : Matrix.of (arthurEntry n 1) = 1 := by
  ext i j
  rw [Matrix.of_apply, ← arthurHom_apply, map_one, Units.val_one]

/-- The binomial weights `binom(n-1, i)` relating the monomial basis to its dual. -/
def arthurBinomial (n : ℕ+) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun i => (((n : ℕ) - 1).choose i : ℂ)

private def upper (s : ℂ) : SL₂ := ⟨!![1, s; 0, 1], by simp [Matrix.det_fin_two]⟩

private def lower (s : ℂ) : SL₂ := ⟨!![1, 0; s, 1], by simp [Matrix.det_fin_two]⟩

private theorem upper_00 (s : ℂ) : (upper s).val 0 0 = 1 := rfl
private theorem upper_01 (s : ℂ) : (upper s).val 0 1 = s := rfl
private theorem upper_10 (s : ℂ) : (upper s).val 1 0 = 0 := rfl
private theorem upper_11 (s : ℂ) : (upper s).val 1 1 = 1 := rfl
private theorem lower_00 (s : ℂ) : (lower s).val 0 0 = 1 := rfl
private theorem lower_01 (s : ℂ) : (lower s).val 0 1 = 0 := rfl
private theorem lower_10 (s : ℂ) : (lower s).val 1 0 = s := rfl
private theorem lower_11 (s : ℂ) : (lower s).val 1 1 = 1 := rfl

private theorem fin_two_ext {A B : Matrix (Fin 2) (Fin 2) ℂ} (h₀₀ : A 0 0 = B 0 0)
    (h₀₁ : A 0 1 = B 0 1) (h₁₀ : A 1 0 = B 1 0) (h₁₁ : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i <;> fin_cases j
  exacts [h₀₀, h₀₁, h₁₀, h₁₁]

/-- The transposition rule for `g`. -/
private def Rule (n : ℕ+) (g : SL₂) : Prop :=
  Matrix.of (arthurEntry n g.transpose) * arthurBinomial n =
    arthurBinomial n * (Matrix.of (arthurEntry n g))ᵀ

private theorem transpose_mul (g h : SL₂) : (g * h).transpose = h.transpose * g.transpose := by
  apply Subtype.ext
  simp [Matrix.SpecialLinearGroup.coe_transpose, Matrix.transpose_mul]

private theorem rule_mul {n : ℕ+} {g h : SL₂} (hg : Rule n g) (hh : Rule n h) :
    Rule n (g * h) := by
  unfold Rule at *
  rw [transpose_mul, arthurEntry_mul, Matrix.mul_assoc, hg, ← Matrix.mul_assoc, hh,
    Matrix.mul_assoc, ← Matrix.transpose_mul, ← arthurEntry_mul]

private theorem coeff_one_add_pow (s : ℂ) (k l : ℕ) :
    ((1 + C s * X : ℂ[X]) ^ k).coeff l = s ^ l * (k.choose l : ℂ) := by
  rw [add_comm, add_pow, finsetSum_coeff]
  have hterm : ∀ x ∈ Finset.range (k + 1), ((C s * X) ^ x * 1 ^ (k - x) *
      (k.choose x : ℂ[X])).coeff l = if l = x then s ^ x * (k.choose x : ℂ) else 0 := by
    intro x _
    rw [show (C s * X) ^ x * 1 ^ (k - x) * (k.choose x : ℂ[X]) =
        C (s ^ x * (k.choose x : ℂ)) * X ^ x by
      rw [one_pow, mul_one, mul_pow, map_mul, C_pow, map_natCast]; ring,
      coeff_C_mul_X_pow]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by simp at h; omega)]
    simp

private theorem entry_upper (n : ℕ+) (s : ℂ) (j i : Fin n) :
    arthurEntry n (upper s) j i = s ^ (i.val - j.val) * (i.val.choose j.val : ℂ) := by
  rw [arthurEntry, upper_00, upper_01, upper_10, upper_11, map_zero, zero_mul, add_zero, map_one,
    one_pow, one_mul, one_mul, add_comm, coeff_X_add_C_pow]

private theorem entry_lower (n : ℕ+) (s : ℂ) (i j : Fin n) :
    arthurEntry n (lower s) i j = if j.val ≤ i.val then
      s ^ (i.val - j.val) * (((n : ℕ) - 1 - j.val).choose (i.val - j.val) : ℂ) else 0 := by
  rw [arthurEntry, lower_00, lower_01, lower_10, lower_11, map_zero, zero_add, map_one, one_mul,
    coeff_mul_X_pow']
  split_ifs
  · exact coeff_one_add_pow s _ _
  · rfl

private theorem rule_upper (n : ℕ+) (s : ℂ) : Rule n (upper s) := by
  have ht : (upper s).transpose = lower s := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  unfold Rule
  rw [ht]
  ext i j
  simp only [arthurBinomial, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply,
    Matrix.of_apply]
  rw [entry_lower, entry_upper]
  split_ifs with hji
  · have hc' : ((((n : ℕ) - 1).choose i.val : ℕ) : ℂ) * ((i.val.choose j.val : ℕ) : ℂ) =
        ((((n : ℕ) - 1).choose j.val : ℕ) : ℂ) *
          ((((n : ℕ) - 1 - j.val).choose (i.val - j.val) : ℕ) : ℂ) := by
      exact_mod_cast Nat.choose_mul (n := (n : ℕ) - 1) hji
    linear_combination (-(s ^ (i.val - j.val))) * hc'
  · rw [Nat.choose_eq_zero_of_lt (show i.val < j.val by omega)]
    simp

private theorem rule_lower (n : ℕ+) (s : ℂ) : Rule n (lower s) := by
  have ht : (lower s).transpose = upper s := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hu := rule_upper n s
  unfold Rule at *
  have hu' := congrArg Matrix.transpose hu
  have hw : (arthurBinomial n)ᵀ = arthurBinomial n := Matrix.diagonal_transpose _
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hw,
    show (upper s).transpose = lower s by
      apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> rfl] at hu'
  rw [ht]
  exact hu'.symm

private theorem det_eq (g : SL₂) : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
  have := g.prop
  rwa [Matrix.det_fin_two] at this

/-- Bruhat-type factorization of an element of `SL₂` with nonzero lower left entry. -/
private theorem decomp (h : SL₂) (a b : ℂ) (hc : h.val 1 0 ≠ 0)
    (ha : a * h.val 1 0 = h.val 0 0 - 1) (hb : b * h.val 1 0 = h.val 1 1 - 1) :
    h = upper a * lower (h.val 1 0) * upper b := by
  have hdet := det_eq h
  apply Subtype.ext
  refine fin_two_ext ?_ ?_ ?_ ?_ <;>
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, upper_00,
      upper_01, upper_10, upper_11, lower_00, lower_01, lower_10, lower_11]
  · linear_combination (-1 : ℂ) * ha
  · apply mul_right_cancel₀ hc
    linear_combination (-1 : ℂ) * hdet - h.val 0 0 * hb - (b * h.val 1 0 + 1) * ha
  · ring
  · linear_combination (-1 : ℂ) * hb

private theorem rule_all (n : ℕ+) (g : SL₂) : Rule n g := by
  have key : ∀ h : SL₂, h.val 1 0 ≠ 0 → Rule n h := by
    intro h hc
    rw [decomp h ((h.val 0 0 - 1) / h.val 1 0) ((h.val 1 1 - 1) / h.val 1 0) hc
      (div_mul_cancel₀ _ hc) (div_mul_cancel₀ _ hc)]
    exact rule_mul (rule_mul (rule_upper n _) (rule_lower n _)) (rule_upper n _)
  by_cases hc : g.val 1 0 = 0
  · have hdet := det_eq g
    have h00 : g.val 0 0 ≠ 0 := by
      intro h0
      rw [h0, hc] at hdet
      simp at hdet
    have hl : lower 1 * lower (-1) = 1 := by
      apply Subtype.ext
      refine fin_two_ext ?_ ?_ ?_ ?_ <;>
        simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, lower_00,
          lower_01, lower_10, lower_11]
    have hg : g = lower 1 * (lower (-1) * g) := by
      rw [← mul_assoc, hl, one_mul]
    rw [hg]
    refine rule_mul (rule_lower n 1) (key _ ?_)
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, lower_10,
      lower_11, hc]
    intro h
    apply h00
    linear_combination -h
  · exact key g hc

private theorem weyl_val : arthurWeyl.val = !![0, -1; 1, 0] := rfl

private theorem inv_val (a : SL₂) : (a⁻¹).val = Matrix.adjugate a.val := rfl

private theorem inv_transpose (a : SL₂) :
    (a⁻¹).transpose = arthurWeyl * a * arthurWeyl⁻¹ := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_transpose, inv_val, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul, inv_val, weyl_val, Matrix.adjugate_fin_two,
    Matrix.adjugate_fin_two]
  refine fin_two_ext ?_ ?_ ?_ ?_ <;>
    simp [Matrix.mul_apply, Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two]

/-- The binomial weights are invertible. -/
def arthurBinomialUnits (n : ℕ+) : (Matrix (Fin n) (Fin n) ℂ)ˣ where
  val := arthurBinomial n
  inv := Matrix.diagonal fun i => ((((n : ℕ) - 1).choose i : ℂ))⁻¹
  val_inv := by
    rw [arthurBinomial, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_sub_one_of_lt i.isLt)).ne')
  inv_val := by
    rw [arthurBinomial, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_sub_one_of_lt i.isLt)).ne')

/-- **`S_n` is self-dual.** The contragredient `a ↦ Sym^(n-1)(a⁻¹)ᵀ` of the symmetric power
is simultaneously conjugate to `Sym^(n-1)`, in the monomial basis of `arthurEntry`. -/
theorem arthurEntry_dual_simConj (n : ℕ+) :
    SimConj (fun a : SL₂ => (Matrix.of (arthurEntry n a⁻¹))ᵀ)
      (fun a => Matrix.of (arthurEntry n a)) := by
  refine ⟨Equiv.refl _, arthurHom n arthurWeyl⁻¹ * arthurBinomialUnits n, fun a => ?_⟩
  have hr := rule_all n a⁻¹
  unfold Rule at hr
  rw [inv_transpose, arthurEntry_mul, arthurEntry_mul] at hr
  have hw : Matrix.of (arthurEntry n arthurWeyl⁻¹) * Matrix.of (arthurEntry n arthurWeyl) = 1 := by
    rw [← arthurEntry_mul, inv_mul_cancel, arthurEntry_one_eq]
  have hval : ((arthurHom n arthurWeyl⁻¹ * arthurBinomialUnits n : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
      Matrix (Fin n) (Fin n) ℂ) = Matrix.of (arthurEntry n arthurWeyl⁻¹) * arthurBinomial n := by
    rw [Units.val_mul]
    congr 1
  rw [hval, Matrix.reindex_refl_refl]
  dsimp only
  calc Matrix.of (arthurEntry n arthurWeyl⁻¹) * arthurBinomial n * (Matrix.of (arthurEntry n a⁻¹))ᵀ
      = Matrix.of (arthurEntry n arthurWeyl⁻¹) * (arthurBinomial n * (Matrix.of (arthurEntry n a⁻¹))ᵀ) :=
        Matrix.mul_assoc _ _ _
    _ = Matrix.of (arthurEntry n arthurWeyl⁻¹) * (Matrix.of (arthurEntry n arthurWeyl) *
          Matrix.of (arthurEntry n a) * Matrix.of (arthurEntry n arthurWeyl⁻¹) * arthurBinomial n) := by
        rw [hr]
    _ = Matrix.of (arthurEntry n a) * (Matrix.of (arthurEntry n arthurWeyl⁻¹) * arthurBinomial n) := by
        simp only [← Matrix.mul_assoc, hw, Matrix.one_mul]

end GlobalGL

end Langlands.Endoscopy.Parameter

/-! ### Segment pieces as blocks -/

namespace Langlands.Endoscopy.CoTempered
open Parameter Parameter.LocalKind Langlands.LocalFactor CommonClosure StandardParameter Matrix

universe u

section Blocks
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

private theorem simConj_congr {X m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {A A' : X → Matrix m m ℂ} {B B' : X → Matrix n n ℂ} (h : SimConj A B)
    (hA : ∀ t, A t = A' t) (hB : ∀ t, B t = B' t) : SimConj A' B' := by
  rwa [← funext hA, ← funext hB]

/-- **A segment piece is a block.** If the piece `σ` of degree `h d` is given in the coordinates
`finProdFinEquiv` by the entries `|w|^(c/2) ω(w) ⊗ Sym^(d-1)(z)`, and `ω` is simultaneously
conjugate to the restriction of `τ` to the Weil group, then `σ` is simultaneously conjugate
to the block `τ |·|^(c/2) ⊠ S_d` of `blockEntry`. -/
theorem simConj_blockEntry_of_formula {h h' : ℕ} {d : ℕ+} {c : ℤ}
    {σ : LRep nonarchimedean (weilSubgroup F E) (h * d)}
    {ω : weilSubgroup F E → Matrix (Fin h) (Fin h) ℂ}
    {τ : LRep nonarchimedean (weilSubgroup F E) h'}
    (hσ : ∀ w z j k r t, (σ.val (w, z)).val (finProdFinEquiv (j, r)) (finProdFinEquiv (k, t)) =
      ((artinNorm F E).half w : ℂ) ^ c * ω w j k * GlobalGL.arthurEntry d z r t)
    (hτ : SimConj ω fun w => (τ.val (w, 1)).val) :
    SimConj (pieceValue ⟨_, σ⟩) (blockEntry F E τ c d) := by
  have hK := (SimConj.kronecker
    (hτ.comp (Prod.fst : weilSubgroup F E × SL₂ → weilSubgroup F E))
    (SimConj.refl fun t : weilSubgroup F E × SL₂ => Matrix.of (GlobalGL.arthurEntry d t.2))).smul
    fun t : weilSubgroup F E × SL₂ => ((artinNorm F E).half t.1 : ℂ) ^ c
  refine simConj_congr ((SimConj.of_reindex finProdFinEquiv _).trans hK) ?_ ?_
  · rintro ⟨w, z⟩
    ext a b
    obtain ⟨⟨j, r⟩, rfl⟩ := finProdFinEquiv.surjective a
    obtain ⟨⟨k, l⟩, rfl⟩ := finProdFinEquiv.surjective b
    simp only [pieceValue, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Matrix.smul_apply,
      kroneckerMap_apply, of_apply, smul_eq_mul, hσ]
    ring
  · rintro ⟨w, z⟩
    ext x y
    simp only [blockEntry, Matrix.smul_apply, kroneckerMap_apply, of_apply, smul_eq_mul]
    ring

private theorem simConj_reflect_core {h h' : ℕ} {d : ℕ+} {c : ℤ}
    {σ ρ : LRep nonarchimedean (weilSubgroup F E) (h * d)}
    {ω : weilSubgroup F E → Matrix (Fin h) (Fin h) ℂ}
    {τ : LRep nonarchimedean (weilSubgroup F E) h'} (a : weilSubgroup F E → weilSubgroup F E)
    (hσ : ∀ w z j k r t, (σ.val (w, z)).val (finProdFinEquiv (j, r)) (finProdFinEquiv (k, t)) =
      ((artinNorm F E).half w : ℂ) ^ c * ω w j k * GlobalGL.arthurEntry d z r t)
    (hρ : ∀ w z, (ρ.val (w, z)).val = ((σ.val (a w, z))⁻¹).valᵀ)
    (ha : ∀ w, (artinNorm F E).half (a w) = (artinNorm F E).half w)
    (hτ : SimConj ω fun w => (τ.val (w, 1)).val)
    (hself : SimConj (fun w => (τ.val (w, 1)).val) fun w => ((τ.val (a w, 1))⁻¹).valᵀ) :
    SimConj (pieceValue ⟨_, ρ⟩) (blockEntry F E τ (-c) d) := by
  have hA : SimConj (fun w => (ω (a w)⁻¹)ᵀ) fun w => (τ.val (w, 1)).val := by
    refine ((hτ.comp fun w => (a w)⁻¹).transpose).trans
      (simConj_congr hself.symm ?_ fun _ => rfl)
    intro w
    rw [← map_inv, Prod.inv_mk, inv_one]
  have hK := (SimConj.kronecker
    (hA.comp (Prod.fst : weilSubgroup F E × SL₂ → weilSubgroup F E))
    ((GlobalGL.arthurEntry_dual_simConj d).comp
      (Prod.snd : weilSubgroup F E × SL₂ → SL₂))).smul
    fun t : weilSubgroup F E × SL₂ => ((artinNorm F E).half t.1 : ℂ) ^ (-c)
  refine simConj_congr ((SimConj.of_reindex finProdFinEquiv _).trans hK) ?_ ?_
  · rintro ⟨w, z⟩
    ext a' b'
    obtain ⟨⟨j, r⟩, rfl⟩ := finProdFinEquiv.surjective a'
    obtain ⟨⟨k, l⟩, rfl⟩ := finProdFinEquiv.surjective b'
    simp only [pieceValue, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Matrix.smul_apply,
      kroneckerMap_apply, transpose_apply, of_apply, smul_eq_mul]
    rw [hρ w z, transpose_apply, ← map_inv σ.val (a w, z), Prod.inv_mk, hσ,
      map_inv (artinNorm F E).half, ha, Complex.ofReal_inv, _root_.inv_zpow']
    ring
  · rintro ⟨w, z⟩
    ext x y
    simp only [blockEntry, Matrix.smul_apply, kroneckerMap_apply, of_apply, smul_eq_mul]
    ring

/-- **The conjugate dual of a segment piece is the opposite block** (untwisted case). In the
situation of `simConj_blockEntry_of_formula`, if `τ` is conjugate self-dual for the untwisted
conjugation data (that is, self-dual), then the reflection `reflect none σ` is simultaneously
conjugate to the block `τ |·|^(-c/2) ⊠ S_d`. -/
theorem simConj_reflect_blockEntry_of_formula_none {h h' : ℕ}
    {d : ℕ+} {c : ℤ} {σ : LRep nonarchimedean (weilSubgroup F E) (h * d)}
    {ω : weilSubgroup F E → Matrix (Fin h) (Fin h) ℂ}
    {τ : LRep nonarchimedean (weilSubgroup F E) h'}
    (hσ : ∀ w z j k r t, (σ.val (w, z)).val (finProdFinEquiv (j, r)) (finProdFinEquiv (k, t)) =
      ((artinNorm F E).half w : ℂ) ^ c * ω w j k * GlobalGL.arthurEntry d z r t)
    (hτ : SimConj ω fun w => (τ.val (w, 1)).val)
    (hself : IsConjugateSelfDual
      (ConjugationData.untwisted (LSource nonarchimedean (weilSubgroup F E))) τ.val) :
    SimConj (pieceValue ⟨_, reflect none σ⟩) (blockEntry F E τ (-c) d) := by
  obtain ⟨A, hA⟩ := hself
  refine simConj_reflect_core id hσ (fun w z => rfl) (fun w => rfl) hτ
    ⟨Equiv.refl _, A, fun w => ?_⟩
  simp only [reindex_refl_refl]
  exact hA (w, 1)

/-- **The conjugate dual of a segment piece is the opposite block** (twisted case). In the
situation of `simConj_blockEntry_of_formula`, if `τ` is conjugate self-dual for the conjugation
data `l.lData` of a quadratic lift `l`, then the reflection `reflect (some l) σ` is
simultaneously conjugate to the block `τ |·|^(-c/2) ⊠ S_d`. -/
theorem simConj_reflect_blockEntry_of_formula_some (l : QuadraticWeilLift F E) {h h' : ℕ}
    {d : ℕ+} {c : ℤ} {σ : LRep nonarchimedean (weilSubgroup F E) (h * d)}
    {ω : weilSubgroup F E → Matrix (Fin h) (Fin h) ℂ}
    {τ : LRep nonarchimedean (weilSubgroup F E) h'}
    (hσ : ∀ w z j k r t, (σ.val (w, z)).val (finProdFinEquiv (j, r)) (finProdFinEquiv (k, t)) =
      ((artinNorm F E).half w : ℂ) ^ c * ω w j k * GlobalGL.arthurEntry d z r t)
    (hτ : SimConj ω fun w => (τ.val (w, 1)).val)
    (hself : IsConjugateSelfDual l.lData τ.val) :
    SimConj (pieceValue ⟨_, reflect (some l) σ⟩) (blockEntry F E τ (-c) d) := by
  obtain ⟨A, hA⟩ := hself
  refine simConj_reflect_core l.action hσ (fun w z => rfl)
    (fun w => congrArg Real.sqrt (l.artinNorm_action w)) hτ ⟨Equiv.refl _, A, fun w => ?_⟩
  simp only [reindex_refl_refl]
  exact hA (w, 1)

/-- **The conjugate dual of a segment piece is the opposite block.** In the situation of
`simConj_blockEntry_of_formula`, if `τ` is conjugate self-dual for the conjugation data of the
lift `q` (the ordinary duality when `q = none`), then the reflection `reflect q σ` is
simultaneously conjugate to the block `τ |·|^(-c/2) ⊠ S_d`. A hypothesis `hself` stated with an
inline `match` of another declaration does not unify with this one; after `cases` on the lift,
use `simConj_reflect_blockEntry_of_formula_none` or `_some` instead. -/
theorem simConj_reflect_blockEntry_of_formula (q : Option (QuadraticWeilLift F E)) {h h' : ℕ}
    {d : ℕ+} {c : ℤ} {σ : LRep nonarchimedean (weilSubgroup F E) (h * d)}
    {ω : weilSubgroup F E → Matrix (Fin h) (Fin h) ℂ}
    {τ : LRep nonarchimedean (weilSubgroup F E) h'}
    (hσ : ∀ w z j k r t, (σ.val (w, z)).val (finProdFinEquiv (j, r)) (finProdFinEquiv (k, t)) =
      ((artinNorm F E).half w : ℂ) ^ c * ω w j k * GlobalGL.arthurEntry d z r t)
    (hτ : SimConj ω fun w => (τ.val (w, 1)).val)
    (hself : IsConjugateSelfDual (match q with
      | none => ConjugationData.untwisted _
      | some l => l.lData) τ.val) :
    SimConj (pieceValue ⟨_, reflect q σ⟩) (blockEntry F E τ (-c) d) := by
  cases q with
  | none => exact simConj_reflect_blockEntry_of_formula_none hσ hτ hself
  | some l => exact simConj_reflect_blockEntry_of_formula_some l hσ hτ hself

end Blocks

section Ordinary
open Langlands.Endoscopy.Classification

universe t v k i g r o l
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x : Key K} {p : B.Presentation x}
    {D : StarData.{u,g,r,i,o}} {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {ρ : Λ}
    {T : StarKeyData D B p} {H : HNTRealization D S ρ}

/-- The piece of a segment `s ∈ H.m₀` of `StarOrdinary` is the block
`τ |·|^(s.mid/2) ⊠ S_(s.len)`, for every `τ` whose restriction to the Weil group is
simultaneously conjugate to `weil s.ρ`. -/
theorem StarOrdinary.segment_simConj (M : StarOrdinary T H) {s : HalfSegment Λ} (hs : s ∈ H.m₀)
    {h' : ℕ} {τ : LRep nonarchimedean (weilSubgroup D.factors.F D.factors.E) h'}
    (hτ : SimConj (fun w => (M.weil s.ρ w).val) fun w => (τ.val (w, 1)).val) :
    SimConj (pieceValue ⟨_, M.segment s⟩) (blockEntry D.factors.F D.factors.E τ s.mid s.len) :=
  simConj_blockEntry_of_formula (ω := fun w => (M.weil s.ρ w).val) (M.formula s hs) hτ

/-- The conjugate dual of the piece of a segment `s ∈ H.m₀` of `StarOrdinary` is the block
`τ |·|^(-s.mid/2) ⊠ S_(s.len)`, for every `τ` as in `StarOrdinary.segment_simConj` that is
conjugate self-dual for the conjugation data of the lift. -/
theorem StarOrdinary.segment_reflect_simConj (M : StarOrdinary T H) {s : HalfSegment Λ}
    (hs : s ∈ H.m₀) {h' : ℕ} {τ : LRep nonarchimedean (weilSubgroup D.factors.F D.factors.E) h'}
    (hτ : SimConj (fun w => (M.weil s.ρ w).val) fun w => (τ.val (w, 1)).val)
    (hself : IsConjugateSelfDual (match D.factors.lift with
      | none => ConjugationData.untwisted _
      | some l => l.lData) τ.val) :
    SimConj (pieceValue ⟨_, reflect D.factors.lift (M.segment s)⟩)
      (blockEntry D.factors.F D.factors.E τ (-s.mid) s.len) := by
  have hσ := M.formula s hs
  revert hself
  generalize D.factors.lift = q
  cases q with
  | none => exact fun hself => simConj_reflect_blockEntry_of_formula_none hσ hτ hself
  | some l => exact fun hself => simConj_reflect_blockEntry_of_formula_some l hσ hτ hself

end Ordinary

end Langlands.Endoscopy.CoTempered
