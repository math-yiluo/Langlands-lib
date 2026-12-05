import Langlands.Shimura.Unitary.HarrisUnitaryBall

/-! # The automorphy factor of the negative-line ball

For an `(r+1) × (r+1)` complex matrix `a = [[A, b], [c, d]]` (blocks of sizes `r` and `1`)
and `z ∈ ℂ^r` with `cz + d ≠ 0`, the fractional map is `a · z = (Az + b)/(cz + d)`
(`harrisBallCoordinates`). This file introduces the scalar factor `j(a, z) = cz + d`
(`ballDenom`) and the matrix factor `J(a, z) = A − (a · z) c` (`ballFactor`), proves the
cocycle identities, the derivative of the fractional map and the determinant identity
`det J(a, z) · j(a, z) = det a`.

For matrices preserving the signature form `diag(1, …, 1, −1)` it proves that `j(a, z) ≠ 0`
on the open ball, that `1 − |a · z|² = (1 − |z|²)/|j(a, z)|²` and that `|det a| = 1`. For the
Hermitian reflection `ballReflection z`, the distinguished component of the Library's
section `harrisBallSectionMatrices`, it computes the block-diagonal factors at the origin and
at `z`, which are inverse to each other. -/

noncomputable section

open Matrix

set_option autoImplicit false

namespace Langlands.Shimura

variable {r : ℕ}

local notation "V" => (Fin r → ℂ)
local notation "N" => (Fin (r + 1) → ℂ)
local notation "A" => Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ
local notation "last" => Fin.last r

/-- The affine column `(z, 1)` of a point of the affine chart. -/
def ballColumn (z : V) : N := Fin.snoc z 1

/-- The column `(w, 0)` of a tangent vector. -/
def ballTangentColumn (w : V) : N := Fin.snoc w 0

/-- The first `r` entries of a column. -/
def ballTop (x : N) : V := fun i => x i.castSucc

/-- The scalar automorphy factor `j(a, z) = cz + d`, the last entry of `a (z, 1)`. -/
def ballDenom (a : A) (z : V) : ℂ := (a *ᵥ ballColumn z) last

/-- The matrix automorphy factor `J(a, z) = A − (a · z) c`. -/
def ballFactor (a : A) (z : V) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun i j => a i.castSucc j.castSucc - harrisBallCoordinates (a, z) i * a last j.castSucc

@[simp] theorem ballColumn_castSucc (z : V) (i : Fin r) : ballColumn z i.castSucc = z i := by
  simp [ballColumn]

@[simp] theorem ballColumn_last (z : V) : ballColumn z last = 1 := by simp [ballColumn]

@[simp] theorem ballTangentColumn_castSucc (w : V) (i : Fin r) :
    ballTangentColumn w i.castSucc = w i := by simp [ballTangentColumn]

@[simp] theorem ballTangentColumn_last (w : V) : ballTangentColumn w last = 0 := by
  simp [ballTangentColumn]

@[simp] theorem ballTop_apply (x : N) (i : Fin r) : ballTop x i = x i.castSucc := rfl

theorem harrisBallCoordinates_apply (a : A) (z : V) (i : Fin r) :
    harrisBallCoordinates (a, z) i = (a *ᵥ ballColumn z) i.castSucc / ballDenom a z := rfl

theorem harrisBallCoordinates_eq (a : A) (z : V) :
    harrisBallCoordinates (a, z) = (ballDenom a z)⁻¹ • ballTop (a *ᵥ ballColumn z) := by
  funext i
  simp [harrisBallCoordinates_apply, div_eq_inv_mul]

theorem mem_harrisBallCoordinateDomain_iff (a : A) (z : V) :
    (a, z) ∈ harrisBallCoordinateDomain r ↔ ballDenom a z ≠ 0 := Iff.rfl

/-- The column `a (z, 1)` is `j(a, z)` times the affine column of `a · z`. -/
theorem mulVec_ballColumn {a : A} {z : V} (h : ballDenom a z ≠ 0) :
    a *ᵥ ballColumn z = ballDenom a z • ballColumn (harrisBallCoordinates (a, z)) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [ballDenom]
  · simp only [Pi.smul_apply, smul_eq_mul, ballColumn_castSucc, harrisBallCoordinates_apply]
    field_simp

theorem ballColumn_add (z w : V) : ballColumn (z + w) = ballColumn z + ballTangentColumn w := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

theorem ballTangentColumn_add (w w' : V) :
    ballTangentColumn (w + w') = ballTangentColumn w + ballTangentColumn w' := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

theorem ballTangentColumn_smul (c : ℂ) (w : V) :
    ballTangentColumn (c • w) = c • ballTangentColumn w := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

/-- `J(a, z) w` is the top part of `a (w, 0)` minus `a · z` times its last entry. -/
theorem ballFactor_mulVec (a : A) (z w : V) :
    ballFactor a z *ᵥ w = ballTop (a *ᵥ ballTangentColumn w) -
      (a *ᵥ ballTangentColumn w) last • harrisBallCoordinates (a, z) := by
  funext i
  simp only [ballFactor, mulVec, dotProduct, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
    Fin.sum_univ_castSucc, ballTangentColumn_castSucc, ballTangentColumn_last, mul_zero,
    add_zero, mul_assoc, ballTop_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The scalar factor is multiplicative: `j(b a, z) = j(b, a · z) j(a, z)`. -/
theorem ballDenom_mul {a b : A} {z : V} (h : ballDenom a z ≠ 0) :
    ballDenom (b * a) z = ballDenom b (harrisBallCoordinates (a, z)) * ballDenom a z := by
  show ((b * a) *ᵥ ballColumn z) last = (b *ᵥ ballColumn _) last * ballDenom a z
  rw [← mulVec_mulVec, mulVec_ballColumn h, mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- The matrix factor is multiplicative: `J(b a, z) = J(b, a · z) J(a, z)`. -/
theorem ballFactor_mul {a b : A} {z : V} (h : ballDenom a z ≠ 0)
    (hb : ballDenom b (harrisBallCoordinates (a, z)) ≠ 0) :
    ballFactor (b * a) z = ballFactor b (harrisBallCoordinates (a, z)) * ballFactor a z := by
  set y := harrisBallCoordinates (a, z) with hy
  have hdecomp (w : V) : a *ᵥ ballTangentColumn w =
      ballTangentColumn (ballFactor a z *ᵥ w) +
        (a *ᵥ ballTangentColumn w) last • ballColumn y := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ballTangentColumn_castSucc,
        ballColumn_castSucc, ballFactor_mulVec, ← hy, ballTop_apply, Pi.sub_apply]
      ring
  have hcomp : harrisBallCoordinates (b * a, z) = harrisBallCoordinates (b, y) :=
    harrisBallCoordinates_mul h
  have hby := mulVec_ballColumn hb
  refine Matrix.toLin'.injective (LinearMap.ext fun w => ?_)
  simp only [Matrix.toLin'_apply, ← mulVec_mulVec]
  rw [ballFactor_mulVec, ballFactor_mulVec, hcomp, ← mulVec_mulVec, hdecomp w, mulVec_add,
    mulVec_smul, hby]
  funext i
  simp only [ballTop_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ballColumn_castSucc, ballColumn_last]
  ring

/-- The scalar factor in coordinates: `j(a, z) = ∑ c_i z_i + d`. -/
theorem ballDenom_eq (a : A) (z : V) :
    ballDenom a z = ∑ i : Fin r, a last i.castSucc * z i + a last last := by
  simp [ballDenom, mulVec, dotProduct, Fin.sum_univ_castSucc]

@[simp] theorem ballDenom_zero (a : A) : ballDenom a 0 = a last last := by
  simp [ballDenom_eq]

/-! ### Block-diagonal matrices -/

/-- The block-diagonal matrix with blocks `P` (size `r`) and `c` (size `1`). -/
def ballLevi (P : Matrix (Fin r) (Fin r) ℂ) (c : ℂ) : A :=
  Matrix.of fun i j => Fin.lastCases (Fin.lastCases c (fun _ => 0) j)
    (fun i' => Fin.lastCases 0 (fun j' => P i' j') j) i

section ballLevi

variable (P : Matrix (Fin r) (Fin r) ℂ) (c : ℂ) (i j : Fin r)

@[simp] theorem ballLevi_castSucc_castSucc : ballLevi P c i.castSucc j.castSucc = P i j := by
  simp [ballLevi]

@[simp] theorem ballLevi_castSucc_last : ballLevi P c i.castSucc last = 0 := by simp [ballLevi]

@[simp] theorem ballLevi_last_castSucc : ballLevi P c last j.castSucc = 0 := by simp [ballLevi]

@[simp] theorem ballLevi_last_last : ballLevi P c last last = c := by simp [ballLevi]

end ballLevi

theorem ballLevi_mul (P Q : Matrix (Fin r) (Fin r) ℂ) (c e : ℂ) :
    ballLevi P c * ballLevi Q e = ballLevi (P * Q) (c * e) := by
  ext i j
  refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_castSucc]

@[simp] theorem ballLevi_one : ballLevi (1 : Matrix (Fin r) (Fin r) ℂ) 1 = 1 := by
  ext i j
  refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j <;>
    simp [Matrix.one_apply, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]

/-- The block-diagonal automorphy factor `(J(a, z), j(a, z))`. -/
def ballLeviFactor (a : A) (z : V) : A := ballLevi (ballFactor a z) (ballDenom a z)

/-- The block-diagonal automorphy factor is a cocycle. -/
theorem ballLeviFactor_mul {a b : A} {z : V} (h : ballDenom a z ≠ 0)
    (hb : ballDenom b (harrisBallCoordinates (a, z)) ≠ 0) :
    ballLeviFactor (b * a) z =
      ballLeviFactor b (harrisBallCoordinates (a, z)) * ballLeviFactor a z := by
  rw [ballLeviFactor, ballLeviFactor, ballLeviFactor, ballLevi_mul, ballFactor_mul h hb,
    ballDenom_mul h]

/-- A matrix commuting with the signature matrix has vanishing off-diagonal blocks. -/
theorem offDiag_eq_zero_of_commute {a : A}
    (ha : a * signatureMatrix (r + 1) r = signatureMatrix (r + 1) r * a) (i : Fin r) :
    a i.castSucc last = 0 ∧ a last i.castSucc = 0 := by
  have h1 := congrFun (congrFun ha i.castSucc) last
  have h2 := congrFun (congrFun ha last) i.castSucc
  simp only [signatureMatrix, mul_diagonal, diagonal_mul, Fin.val_castSucc, Fin.val_last,
    i.isLt, lt_irrefl, ite_true, ite_false, mul_one, one_mul, mul_neg, neg_mul] at h1 h2
  constructor
  · linear_combination (-1 / 2 : ℂ) * h1
  · linear_combination (1 / 2 : ℂ) * h2

/-- On a block-diagonal matrix the factor at the origin is the matrix itself. -/
theorem ballLeviFactor_zero_of_commute {a : A}
    (ha : a * signatureMatrix (r + 1) r = signatureMatrix (r + 1) r * a) :
    ballLeviFactor a 0 = a := by
  ext i j
  refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
  · simp [ballLeviFactor]
  · simp [ballLeviFactor, (offDiag_eq_zero_of_commute ha j').2]
  · simp [ballLeviFactor, (offDiag_eq_zero_of_commute ha i').1]
  · simp [ballLeviFactor, ballFactor, (offDiag_eq_zero_of_commute ha j').2]

/-! ### The derivative of the fractional map -/

/-- The linear map `w ↦ (w, 0)`. -/
def ballTangentLinear : V →L[ℂ] N :=
  LinearMap.toContinuousLinearMap
    { toFun := ballTangentColumn
      map_add' := ballTangentColumn_add
      map_smul' := ballTangentColumn_smul }

/-- The projection to the first `r` entries. -/
def ballTopLinear : N →L[ℂ] V :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.castSucc

@[simp] theorem ballTangentLinear_apply (w : V) : ballTangentLinear w = ballTangentColumn w := rfl

@[simp] theorem ballTopLinear_apply (x : N) : ballTopLinear x = ballTop x := rfl

theorem hasFDerivAt_mulVec_ballColumn (a : A) (z : V) :
    HasFDerivAt (fun w : V => a *ᵥ ballColumn w)
      ((LinearMap.toContinuousLinearMap (Matrix.toLin' a)).comp ballTangentLinear) z := by
  have h := ((LinearMap.toContinuousLinearMap (Matrix.toLin' a)).comp
    ballTangentLinear).hasFDerivAt (x := z) |>.const_add (a *ᵥ ballColumn 0)
  convert h using 1
  funext w
  simp [← mulVec_add, ← ballColumn_add]

/-- The complex derivative of `z ↦ a · z` is `j(a, z)⁻¹ J(a, z)`. -/
theorem hasFDerivAt_harrisBallCoordinates {a : A} {z : V} (h : ballDenom a z ≠ 0) :
    HasFDerivAt (fun w => harrisBallCoordinates (a, w))
      ((ballDenom a z)⁻¹ • LinearMap.toContinuousLinearMap (Matrix.toLin' (ballFactor a z))) z := by
  have hcol := hasFDerivAt_mulVec_ballColumn a z
  have hden : HasFDerivAt (fun w => ballDenom a w)
      ((ContinuousLinearMap.proj last).comp
        ((LinearMap.toContinuousLinearMap (Matrix.toLin' a)).comp ballTangentLinear)) z :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (r + 1) => ℂ) last).hasFDerivAt.comp z
      hcol
  have htop := ballTopLinear.hasFDerivAt.comp z hcol
  have hinv := (hasFDerivAt_inv h).comp z hden
  have hsmul := hinv.smul htop
  convert hsmul using 1
  · funext w
    exact harrisBallCoordinates_eq a w
  · refine ContinuousLinearMap.ext fun w => funext fun i => ?_
    have hJ := congrFun (ballFactor_mulVec a z w) i
    simp only [_root_.smul_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLin'_apply, Pi.smul_apply, smul_eq_mul] at hJ ⊢
    simp only [_root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, ballTangentLinear_apply,
      ballTopLinear_apply, Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ballTop_apply]
    rw [hJ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ballTop_apply,
      harrisBallCoordinates_apply]
    have h' : (a *ᵥ ballColumn z) last ≠ 0 := h
    simp only [ballDenom]
    field_simp
    ring

/-! ### The determinant -/

/-- The upper unipotent matrix `[[1, z], [0, 1]]`. -/
def ballUnipotent (z : V) : A := 1 + vecMulVec (ballTangentColumn z) (Pi.single last 1)

theorem det_ballUnipotent (z : V) : (ballUnipotent z).det = 1 := by
  rw [ballUnipotent, vecMulVec_eq (ι := Unit), det_one_add_replicateCol_mul_replicateRow]
  simp

/-- `det J(a, z) · j(a, z) = det a`. -/
theorem det_ballFactor_mul_ballDenom {a : A} {z : V} (h : ballDenom a z ≠ 0) :
    (ballFactor a z).det * ballDenom a z = a.det := by
  set y := harrisBallCoordinates (a, z) with hy
  have hcol := mulVec_ballColumn h
  set M := ballUnipotent (-y) * a * ballUnipotent z with hM
  have hdet : M.det = a.det := by
    rw [hM, det_mul, det_mul, det_ballUnipotent, det_ballUnipotent, one_mul, mul_one]
  have hentry (i j : Fin (r + 1)) : M i j = a i j + ballTangentColumn (-y) i * a last j +
      (a *ᵥ ballTangentColumn z) i * (Pi.single last 1 : N) j +
      ballTangentColumn (-y) i * (a *ᵥ ballTangentColumn z) last * (Pi.single last 1 : N) j := by
    simp only [hM, ballUnipotent, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
    simp only [vecMulVec_mul, mul_vecMulVec, single_one_vecMul, Matrix.row_apply']
    have hv : (vecMulVec (ballTangentColumn (-y)) (a last) *ᵥ ballTangentColumn z) i =
        ballTangentColumn (-y) i * (a *ᵥ ballTangentColumn z) last := by
      simp only [mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, mul_assoc]
    simp only [Matrix.add_apply, vecMulVec_apply, hv]
    ring
  have hsplit (i : Fin (r + 1)) : (a *ᵥ ballTangentColumn z) i + a i last =
      ballDenom a z * ballColumn y i := by
    have hc := congrFun hcol i
    have hb : ballColumn z = ballTangentColumn z + Pi.single last 1 := by
      funext k
      refine Fin.lastCases ?_ (fun k' => ?_) k <;> simp
    rw [hb, mulVec_add, mulVec_single_one] at hc
    simpa [← hy] using hc
  have hlast : M last last = ballDenom a z := by
    rw [hentry]
    have := hsplit last
    simp only [ballColumn_last, mul_one] at this
    simp only [ballTangentColumn_last, zero_mul, add_zero, Pi.single_eq_same, mul_one]
    rw [← this]
    ring
  have hcol0 (i : Fin r) : M i.castSucc last = 0 := by
    rw [hentry]
    have h1 := hsplit i.castSucc
    have h2 := hsplit last
    simp only [ballColumn_castSucc, ballColumn_last, mul_one] at h1 h2
    simp only [ballTangentColumn_castSucc, Pi.neg_apply, Pi.single_eq_same, mul_one]
    linear_combination h1 - y i * h2
  have hblock (i j : Fin r) : M i.castSucc j.castSucc = ballFactor a z i j := by
    rw [hentry]
    simp [ballFactor, ← hy, Fin.castSucc_ne_last, sub_eq_add_neg]
  rw [← hdet, det_succ_column M last, Fin.sum_univ_castSucc]
  simp only [hcol0, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, hlast,
    Fin.succAbove_last, Fin.val_last]
  rw [Even.neg_one_pow ⟨r, rfl⟩, one_mul, mul_comm]
  congr 2
  ext i j
  exact (hblock i j).symm

/-! ### Matrices preserving the Hermitian form -/

theorem mem_harrisNegativeBallSet_iff (z : V) : z ∈ harrisNegativeBallSet r ↔ harrisBallNormSq z < 1 :=
  Iff.rfl

/-- The Hermitian form in coordinates. -/
theorem harrisColumnPairing_apply (x y : N) : harrisColumnPairing x y =
    (∑ i : Fin r, star (x i.castSucc) * y i.castSucc) - star (x last) * y last := by
  simp only [harrisColumnPairing, signatureMatrix, dotProduct, mulVec_diagonal, Pi.star_apply,
    Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, Fin.is_lt, lt_irrefl, ite_true,
    ite_false, one_mul, neg_one_mul, mul_neg, sub_eq_add_neg]

theorem harrisColumnPairing_ballColumn (z : V) :
    harrisColumnPairing (ballColumn z) (ballColumn z) = ((harrisBallNormSq z - 1 : ℝ) : ℂ) := by
  rw [harrisColumnPairing_apply]
  simp only [ballColumn_castSucc, ballColumn_last, star_one, mul_one, harrisBallNormSq,
    Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_one]
  congr 1
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Complex.normSq_eq_conj_mul_self]
  rfl

theorem harrisColumnPairing_smul (c : ℂ) (x : N) :
    harrisColumnPairing (c • x) (c • x) = (Complex.normSq c : ℂ) * harrisColumnPairing x x := by
  simp only [harrisColumnPairing, mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, Complex.normSq_eq_conj_mul_self]
  rw [← mul_assoc, mul_comm c]
  rfl

theorem harrisColumnPairing_mulVec {a : A}
    (ha : star a * signatureMatrix (r + 1) r * a = signatureMatrix (r + 1) r) (x y : N) :
    harrisColumnPairing (a *ᵥ x) (a *ᵥ y) = harrisColumnPairing x y := by
  unfold harrisColumnPairing
  simp only [star_mulVec, mulVec_mulVec, dotProduct_mulVec, vecMul_vecMul,
    ← star_eq_conjTranspose, ← Matrix.mul_assoc, ha]

/-- A matrix preserving the form has nonzero scalar factor on the open ball. -/
theorem ballDenom_ne_zero {a : A}
    (ha : star a * signatureMatrix (r + 1) r * a = signatureMatrix (r + 1) r) {z : V}
    (hz : harrisBallNormSq z < 1) : ballDenom a z ≠ 0 := by
  intro h0
  have hp := harrisColumnPairing_mulVec ha (ballColumn z) (ballColumn z)
  rw [harrisColumnPairing_ballColumn, harrisColumnPairing_apply] at hp
  have hl : (a *ᵥ ballColumn z) last = 0 := h0
  rw [hl, star_zero, zero_mul, sub_zero] at hp
  have hre := congrArg Complex.re hp
  simp only [Complex.re_sum, Complex.ofReal_re] at hre
  have hnn : 0 ≤ ∑ i : Fin r, (star ((a *ᵥ ballColumn z) i.castSucc) *
      (a *ᵥ ballColumn z) i.castSucc).re := by
    refine Finset.sum_nonneg fun i _ => ?_
    rw [show ∀ w : ℂ, star w * w = (Complex.normSq w : ℂ) from
      fun w => (Complex.normSq_eq_conj_mul_self).symm, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  linarith

/-- The defining identity of the ball: `1 − |a · z|² = (1 − |z|²) / |j(a, z)|²`. -/
theorem one_sub_ballNormSq_harrisBallCoordinates {a : A}
    (ha : star a * signatureMatrix (r + 1) r * a = signatureMatrix (r + 1) r) {z : V}
    (h : ballDenom a z ≠ 0) :
    1 - harrisBallNormSq (harrisBallCoordinates (a, z)) =
      (1 - harrisBallNormSq z) / Complex.normSq (ballDenom a z) := by
  have hp := harrisColumnPairing_mulVec ha (ballColumn z) (ballColumn z)
  rw [mulVec_ballColumn h, harrisColumnPairing_smul, harrisColumnPairing_ballColumn,
    harrisColumnPairing_ballColumn, ← Complex.ofReal_mul, Complex.ofReal_inj] at hp
  have hn : Complex.normSq (ballDenom a z) ≠ 0 := Complex.normSq_eq_zero.not.mpr h
  field_simp
  linarith

/-- A matrix preserving the form has determinant of absolute value one. -/
theorem normSq_det_eq_one {a : A}
    (ha : star a * signatureMatrix (r + 1) r * a = signatureMatrix (r + 1) r) :
    Complex.normSq a.det = 1 := by
  have hJ : (signatureMatrix (r + 1) r).det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det (signatureMatrix_sq (r + 1) r)
    rw [det_mul, h0, zero_mul, det_one] at this
    exact zero_ne_one this
  have hd := congrArg Matrix.det ha
  rw [det_mul, det_mul, star_eq_conjTranspose, det_conjTranspose] at hd
  have : star a.det * a.det = 1 := by
    have h2 : (star a.det * a.det - 1) * (signatureMatrix (r + 1) r).det = 0 := by
      linear_combination hd
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact sub_eq_zero.mp h3
    · exact absurd h3 hJ
  have h4 := Complex.normSq_eq_conj_mul_self (z := a.det)
  rw [← Complex.ofReal_inj, h4]
  exact this

/-! ### The reflection section -/

/-- The height `h(z) = √(1 − |z|²)`. -/
def ballHeight (z : V) : ℝ := Real.sqrt (1 - harrisBallNormSq z)

theorem ballHeight_pos {z : V} (hz : harrisBallNormSq z < 1) : 0 < ballHeight z :=
  Real.sqrt_pos.mpr (by linarith)

theorem ballHeight_sq {z : V} (hz : harrisBallNormSq z < 1) : ballHeight z ^ 2 = 1 - harrisBallNormSq z :=
  Real.sq_sqrt (by linarith)

/-- The column `(z, 1 + h(z))` defining the reflection. -/
def ballReflectionColumn (z : V) : N := Fin.snoc z (1 + (ballHeight z : ℂ))

/-- The Hermitian reflection `1 − 2 v v^* J / ⟨v, v⟩` in `v = (z, 1 + h(z))`. -/
def ballReflection (z : V) : A :=
  1 - (2 / harrisColumnPairing (ballReflectionColumn z) (ballReflectionColumn z)) •
    vecMulVec (ballReflectionColumn z) (star (ballReflectionColumn z) ᵥ* signatureMatrix (r + 1) r)

/-- The distinguished component of the Library's ball section is the reflection. -/
theorem harrisBallSectionMatrices_self {I : Type} [DecidableEq I] (d : I) (z : V) :
    harrisBallSectionMatrices I d z d = ballReflection z := by
  simp only [harrisBallSectionMatrices, ite_true]
  rfl

theorem harrisColumnPairing_ballReflectionColumn {z : V} (hz : harrisBallNormSq z < 1) :
    harrisColumnPairing (ballReflectionColumn z) (ballReflectionColumn z) =
      -2 * (ballHeight z : ℂ) * (1 + ballHeight z) := by
  have hsq := ballHeight_sq hz
  rw [harrisColumnPairing_apply]
  simp only [ballReflectionColumn, Fin.snoc_castSucc, Fin.snoc_last, star_add, star_one,
    Complex.star_def, Complex.conj_ofReal]
  have hsum : ∑ i : Fin r, (starRingEnd ℂ) (z i) * z i = ((harrisBallNormSq z : ℝ) : ℂ) := by
    simp only [harrisBallNormSq, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => (Complex.normSq_eq_conj_mul_self).symm
  rw [hsum, show (harrisBallNormSq z : ℂ) = 1 - ((ballHeight z ^ 2 : ℝ) : ℂ) by
    rw [hsq]; push_cast; ring]
  push_cast
  ring

theorem ballReflection_apply {z : V} (hz : harrisBallNormSq z < 1) (i j : Fin (r + 1)) :
    ballReflection z i j = (1 : A) i j + ballReflectionColumn z i *
      ((star (ballReflectionColumn z) ᵥ* signatureMatrix (r + 1) r) j) /
        ((ballHeight z : ℂ) * (1 + ballHeight z)) := by
  have hh : (ballHeight z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ballHeight_pos hz).ne'
  have hh1 : (1 + (ballHeight z : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by linarith [ballHeight_pos hz])
  rw [ballReflection, harrisColumnPairing_ballReflectionColumn hz]
  simp only [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  field_simp
  ring

theorem star_ballReflectionColumn_vecMul (z : V) (i : Fin (r + 1)) :
    (star (ballReflectionColumn z) ᵥ* signatureMatrix (r + 1) r) i =
      Fin.lastCases (-(1 + (ballHeight z : ℂ))) (fun j => star (z j)) i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [signatureMatrix, vecMul_diagonal, ballReflectionColumn, Complex.conj_ofReal]
  · simp [signatureMatrix, vecMul_diagonal, ballReflectionColumn]

theorem ballReflection_castSucc_castSucc {z : V} (hz : harrisBallNormSq z < 1) (i j : Fin r) :
    ballReflection z i.castSucc j.castSucc = (1 : Matrix (Fin r) (Fin r) ℂ) i j +
      z i * star (z j) / ((ballHeight z : ℂ) * (1 + ballHeight z)) := by
  rw [ballReflection_apply hz, star_ballReflectionColumn_vecMul z]
  simp [ballReflectionColumn, Matrix.one_apply]

theorem ballReflection_castSucc_last {z : V} (hz : harrisBallNormSq z < 1) (i : Fin r) :
    ballReflection z i.castSucc last = -z i / ballHeight z := by
  have hh : (ballHeight z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ballHeight_pos hz).ne'
  have hh1 : (1 + (ballHeight z : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by linarith [ballHeight_pos hz])
  rw [ballReflection_apply hz, star_ballReflectionColumn_vecMul z]
  simp only [Matrix.one_apply_ne (Fin.castSucc_ne_last i), Fin.lastCases_last,
    ballReflectionColumn, Fin.snoc_castSucc, zero_add]
  field_simp

theorem ballReflection_last_castSucc {z : V} (hz : harrisBallNormSq z < 1) (j : Fin r) :
    ballReflection z last j.castSucc = star (z j) / ballHeight z := by
  have hh : (ballHeight z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ballHeight_pos hz).ne'
  have hh1 : (1 + (ballHeight z : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by linarith [ballHeight_pos hz])
  rw [ballReflection_apply hz, star_ballReflectionColumn_vecMul z]
  simp only [Matrix.one_apply_ne (Fin.castSucc_ne_last j).symm, Fin.lastCases_castSucc,
    ballReflectionColumn, Fin.snoc_last, zero_add]
  field_simp

theorem ballReflection_last_last {z : V} (hz : harrisBallNormSq z < 1) :
    ballReflection z last last = -1 / ballHeight z := by
  have hh : (ballHeight z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ballHeight_pos hz).ne'
  have hh1 : (1 + (ballHeight z : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by linarith [ballHeight_pos hz])
  rw [ballReflection_apply hz, star_ballReflectionColumn_vecMul z]
  simp only [Matrix.one_apply_eq, Fin.lastCases_last, ballReflectionColumn, Fin.snoc_last]
  field_simp
  ring

/-- The reflection is an involution. -/
theorem ballReflection_mul_self {z : V} (hz : harrisBallNormSq z < 1) :
    ballReflection z * ballReflection z = 1 := by
  have hp := harrisColumnPairing_ballReflectionColumn hz
  have hne : harrisColumnPairing (ballReflectionColumn z) (ballReflectionColumn z) ≠ 0 := by
    rw [hp]
    have hh : (ballHeight z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ballHeight_pos hz).ne'
    have hh1 : (1 + (ballHeight z : ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.mpr (by linarith [ballHeight_pos hz])
    exact mul_ne_zero (mul_ne_zero (by norm_num) hh) hh1
  set v := ballReflectionColumn z
  set c := 2 / harrisColumnPairing v v
  have hvv : (star v ᵥ* signatureMatrix (r + 1) r) ⬝ᵥ v = harrisColumnPairing v v := by
    rw [harrisColumnPairing, dotProduct_mulVec]
  have hc : c * c * harrisColumnPairing v v = 2 * c := by
    simp only [c]; field_simp
  set P := vecMulVec v (star v ᵥ* signatureMatrix (r + 1) r)
  have hP : P * P = harrisColumnPairing v v • P := by
    rw [vecMulVec_mul_vecMulVec, hvv]
    ext i j
    simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, P]
    ring
  have hR : ballReflection z = 1 - c • P := rfl
  clear_value c P
  rw [hR, sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.smul_mul, Matrix.mul_smul, hP, smul_smul, smul_smul]
  linear_combination (norm := module) hc • P


/-! ### The section factor -/

@[simp] theorem ballDenom_one (z : V) : ballDenom 1 z = 1 := by simp [ballDenom]

@[simp] theorem harrisBallCoordinates_one (z : V) : harrisBallCoordinates (1, z) = z := by
  funext i
  simp [harrisBallCoordinates_apply]

@[simp] theorem ballFactor_one (z : V) : ballFactor 1 z = 1 := by
  ext i j
  simp [ballFactor, Matrix.one_apply, (Fin.castSucc_ne_last j).symm]

@[simp] theorem ballLeviFactor_one (z : V) : ballLeviFactor 1 z = 1 := by
  simp [ballLeviFactor]

private theorem ballHeight_ne_zero {z : V} (hz : harrisBallNormSq z < 1) : (ballHeight z : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (ballHeight_pos hz).ne'

private theorem one_add_ballHeight_ne_zero {z : V} (hz : harrisBallNormSq z < 1) :
    (1 + (ballHeight z : ℂ)) ≠ 0 := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_add]
  exact Complex.ofReal_ne_zero.mpr (by linarith [ballHeight_pos hz])

private theorem sum_star_mul_self (z : V) :
    ∑ k : Fin r, star (z k) * z k = ((harrisBallNormSq z : ℝ) : ℂ) := by
  simp only [harrisBallNormSq, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun k _ => (Complex.normSq_eq_conj_mul_self).symm

private theorem ballNormSq_eq_ballHeight {z : V} (hz : harrisBallNormSq z < 1) :
    ((harrisBallNormSq z : ℝ) : ℂ) = 1 - (ballHeight z : ℂ) ^ 2 := by
  rw [← Complex.ofReal_pow, ballHeight_sq hz]
  push_cast
  ring

theorem ballDenom_ballReflection_zero {z : V} (hz : harrisBallNormSq z < 1) :
    ballDenom (ballReflection z) 0 = -1 / ballHeight z := by
  rw [ballDenom_zero, ballReflection_last_last hz]

theorem harrisBallCoordinates_ballReflection_zero {z : V} (hz : harrisBallNormSq z < 1) :
    harrisBallCoordinates (ballReflection z, 0) = z := by
  funext i
  rw [harrisBallCoordinates_zero_apply, ballReflection_castSucc_last hz,
    ballReflection_last_last hz]
  field_simp [ballHeight_ne_zero hz]

theorem ballDenom_ballReflection_self {z : V} (hz : harrisBallNormSq z < 1) :
    ballDenom (ballReflection z) z = -ballHeight z := by
  have hh := ballHeight_ne_zero hz
  rw [ballDenom_eq]
  simp only [ballReflection_last_castSucc hz, ballReflection_last_last hz, div_mul_eq_mul_div,
    ← Finset.sum_div, sum_star_mul_self, ballNormSq_eq_ballHeight hz]
  field_simp
  ring

theorem mulVec_ballColumn_ballReflection_self {z : V} (hz : harrisBallNormSq z < 1) (i : Fin r) :
    (ballReflection z *ᵥ ballColumn z) i.castSucc = 0 := by
  have hh := ballHeight_ne_zero hz
  have hh1 := one_add_ballHeight_ne_zero hz
  simp only [mulVec, dotProduct, Fin.sum_univ_castSucc, ballColumn_castSucc, ballColumn_last,
    mul_one, ballReflection_castSucc_castSucc hz, ballReflection_castSucc_last hz, add_mul,
    Finset.sum_add_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, div_mul_eq_mul_div, ← Finset.sum_div, mul_assoc,
    ← Finset.mul_sum, sum_star_mul_self, ballNormSq_eq_ballHeight hz]
  field_simp
  ring

theorem harrisBallCoordinates_ballReflection_self {z : V} (hz : harrisBallNormSq z < 1) :
    harrisBallCoordinates (ballReflection z, z) = 0 := by
  funext i
  rw [harrisBallCoordinates_apply, mulVec_ballColumn_ballReflection_self hz, zero_div]
  rfl

/-- The inverse section factor `A(z)⁻¹ = (1 + z z^*/(h(1 + h)), −h)`. -/
theorem ballLeviFactor_ballReflection_self {z : V} (hz : harrisBallNormSq z < 1) :
    ballLeviFactor (ballReflection z) z =
      ballLevi (1 + (((ballHeight z : ℂ) * (1 + ballHeight z))⁻¹) • vecMulVec z (star z))
        (-ballHeight z) := by
  rw [ballLeviFactor, ballDenom_ballReflection_self hz]
  congr 1
  ext i j
  simp only [ballFactor, Matrix.of_apply, harrisBallCoordinates_ballReflection_self hz,
    Pi.zero_apply, zero_mul, sub_zero, ballReflection_castSucc_castSucc hz, Matrix.add_apply,
    Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul]
  field_simp

/-- The section factor `A(z) = (1 − z z^*/(1 + h), −1/h)`. -/
theorem ballLeviFactor_ballReflection_zero {z : V} (hz : harrisBallNormSq z < 1) :
    ballLeviFactor (ballReflection z) 0 =
      ballLevi (1 - ((1 + (ballHeight z : ℂ))⁻¹) • vecMulVec z (star z))
        (-1 / ballHeight z) := by
  have hh := ballHeight_ne_zero hz
  have hh1 := one_add_ballHeight_ne_zero hz
  rw [ballLeviFactor, ballDenom_ballReflection_zero hz]
  congr 1
  ext i j
  simp only [ballFactor, Matrix.of_apply, harrisBallCoordinates_ballReflection_zero hz,
    ballReflection_castSucc_castSucc hz, ballReflection_last_castSucc hz, Matrix.sub_apply,
    Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul]
  field_simp
  ring

/-- The two section factors are inverse to each other. -/
theorem ballLeviFactor_ballReflection_self_mul_zero {z : V} (hz : harrisBallNormSq z < 1) :
    ballLeviFactor (ballReflection z) z * ballLeviFactor (ballReflection z) 0 = 1 := by
  have h0 : ballDenom (ballReflection z) 0 ≠ 0 := by
    rw [ballDenom_ballReflection_zero hz]
    exact div_ne_zero (neg_ne_zero.mpr one_ne_zero) (ballHeight_ne_zero hz)
  have h1 : ballDenom (ballReflection z) (harrisBallCoordinates (ballReflection z, 0)) ≠ 0 := by
    rw [harrisBallCoordinates_ballReflection_zero hz, ballDenom_ballReflection_self hz]
    exact neg_ne_zero.mpr (ballHeight_ne_zero hz)
  have := ballLeviFactor_mul h0 h1
  rw [ballReflection_mul_self hz, ballLeviFactor_one,
    harrisBallCoordinates_ballReflection_zero hz] at this
  exact this.symm

theorem ballLeviFactor_ballReflection_zero_mul_self {z : V} (hz : harrisBallNormSq z < 1) :
    ballLeviFactor (ballReflection z) 0 * ballLeviFactor (ballReflection z) z = 1 := by
  have h0 : ballDenom (ballReflection z) z ≠ 0 := by
    rw [ballDenom_ballReflection_self hz]
    exact neg_ne_zero.mpr (ballHeight_ne_zero hz)
  have h1 : ballDenom (ballReflection z) (harrisBallCoordinates (ballReflection z, z)) ≠ 0 := by
    rw [harrisBallCoordinates_ballReflection_self hz, ballDenom_ballReflection_zero hz]
    exact div_ne_zero (neg_ne_zero.mpr one_ne_zero) (ballHeight_ne_zero hz)
  have := ballLeviFactor_mul h0 h1
  rw [ballReflection_mul_self hz, ballLeviFactor_one,
    harrisBallCoordinates_ballReflection_self hz] at this
  exact this.symm

end Langlands.Shimura
