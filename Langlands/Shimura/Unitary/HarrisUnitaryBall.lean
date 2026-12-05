import Langlands.Shimura.Unitary.HarrisUnitaryLieModel
import Langlands.Shimura.Unitary.HarrisDistinguishedCompactFactor
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.GroupTheory.GroupAction.Quotient

/-! # The negative-line ball of the norm-one group -/

noncomputable section

open Matrix Set
open scoped ContDiff Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.Shimura

variable {r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "V" => (Fin r → ℂ)
local notation "N" => (Fin (r + 1) → ℂ)
local notation "A" => Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ
local notation "G" => HarrisUnitaryGroup (r + 1) I d
local notation "K" => harrisUnitaryCompact (r + 1) I d
local notation "J" => signatureMatrix (r + 1) r
local notation "last" => Fin.last r
local notation "σ" => harrisArchimedeanInvolution (r + 1) I d

/-- The squared Euclidean norm `∑ᵢ |zᵢ|²` on `ℂ^r`. -/
def harrisBallNormSq (z : Fin r → ℂ) : ℝ :=
  ∑ i, Complex.normSq (z i)

theorem harrisBallNormSq_nonneg (z : V) : 0 ≤ harrisBallNormSq z :=
  Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (z i)

theorem continuous_harrisBallNormSq : Continuous (harrisBallNormSq : V → ℝ) :=
  continuous_finsetSum _ fun i _ => Complex.continuous_normSq.comp (continuous_apply i)

/-- The open complex ball of negative lines, in the coordinates `[z : 1]`. -/
def harrisNegativeBallSet (r : ℕ) : Set (Fin r → ℂ) :=
  {z | ∑ i, Complex.normSq (z i) < 1}

/-- The affine coordinates on the negative lines of the distinguished factor. -/
abbrev HarrisNegativeBall (r : ℕ) := ↥(harrisNegativeBallSet r)

/-- The ball is open in its affine space. -/
theorem isOpen_harrisNegativeBallSet (r : ℕ) : IsOpen (harrisNegativeBallSet r) :=
  isOpen_lt
    (continuous_finsetSum _ (fun i _ => Complex.continuous_normSq.comp (continuous_apply i)))
    continuous_const

/-- Euclidean convexity of the affine ball. -/
theorem convex_harrisNegativeBallSet (r : ℕ) : Convex ℝ (harrisNegativeBallSet r) := by
  let e : (Fin r → ℂ) →ₗ[ℝ] EuclideanSpace ℂ (Fin r) :=
    (WithLp.linearEquiv 2 ℝ (Fin r → ℂ)).symm.toLinearMap
  have he : harrisNegativeBallSet r = e ⁻¹' Metric.ball 0 1 := by
    ext z
    change (∑ i, Complex.normSq (z i) < 1) ↔ e z ∈ Metric.ball 0 1
    rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.norm_sq_eq]
    simp [e, Complex.normSq_eq_norm_sq]
  rw [he]
  exact (convex_ball (0 : EuclideanSpace ℂ (Fin r)) 1).linear_preimage e

/-- The origin, corresponding to the distinguished negative coordinate line. -/
def harrisBallOrigin (r : ℕ) : HarrisNegativeBall r := ⟨0, by simp [harrisNegativeBallSet]⟩

private def sign (i : Fin (r + 1)) : ℂ := if i.val < r then 1 else -1

private theorem sign_castSucc (i : Fin r) : sign i.castSucc = 1 := by simp [sign, i.isLt]

private theorem sign_last : sign last = -1 := by simp [sign]

/-- The Hermitian pairing of signature `(r, 1)` on distinguished columns. -/
def harrisColumnPairing (x y : N) : ℂ := star x ⬝ᵥ (J *ᵥ y)

private theorem pairing_apply (x y : N) : harrisColumnPairing x y =
    (∑ i : Fin r, star (x i.castSucc) * y i.castSucc) - star (x last) * y last := by
  unfold harrisColumnPairing
  simp only [signatureMatrix, dotProduct, mulVec_diagonal, Pi.star_apply]
  rw [Fin.sum_univ_castSucc]
  change (∑ i : Fin r, star (x i.castSucc) * (sign i.castSucc * y i.castSucc)) +
    star (x last) * (sign last * y last) = _
  simp only [sign_castSucc, sign_last, one_mul, neg_one_mul, mul_neg, sub_eq_add_neg]

private theorem pairing_self (x : N) : harrisColumnPairing x x =
    ((∑ i : Fin r, Complex.normSq (x i.castSucc)) - Complex.normSq (x last) : ℝ) := by
  rw [pairing_apply]
  simp only [Complex.ofReal_sub, Complex.ofReal_sum]
  simp only [show ∀ z : ℂ, star z * z = (Complex.normSq z : ℂ) from
    fun z => (mul_comm _ _).trans (Complex.mul_conj z)]

omit [Fintype I] in
/-- The actual distinguished component of a norm-one point preserves the Hermitian form. -/
theorem harrisUnitaryMatrix_preserves_signature (g : G) :
    star (harrisUnitaryMatrix g d) * J * harrisUnitaryMatrix g d = J := by
  let x := harrisUnitaryMatrix g
  let y := harrisUnitaryMatrix g⁻¹
  have he : x * σ x = 1 := ((σ).mem_unitary_iff g.val).mp g.property
  have hxy : y * x = 1 := Units.inv_mul g.val
  have hσ : σ x = y := by
    calc σ x = (y * x) * σ x := by rw [hxy, one_mul]
      _ = y := by rw [mul_assoc, he, mul_one]
  have hform : σ x * x = 1 := by rw [hσ]; exact hxy
  have hd : σ x d * x d = 1 := congrFun hform d
  have hσd : σ x d = J * star (x d) * J := by
    change signatureAdjoint (r + 1) (if d = d then r + 1 - 1 else r + 1) (x d) = _
    rw [ite_eq_left rfl, Nat.add_sub_cancel]
    rfl
  rw [hσd] at hd
  have hh := congrArg (fun z : A => J * z) hd
  simpa only [← mul_assoc, signatureMatrix_sq, one_mul, mul_one] using hh

omit [Fintype I] in
private theorem pairing_mulVec (g : G) (x y : N) :
    harrisColumnPairing (harrisUnitaryMatrix g d *ᵥ x) (harrisUnitaryMatrix g d *ᵥ y) =
      harrisColumnPairing x y := by
  unfold harrisColumnPairing
  simp only [star_mulVec, mulVec_mulVec, dotProduct_mulVec, vecMul_vecMul,
    ← star_eq_conjTranspose, ← Matrix.mul_assoc, harrisUnitaryMatrix_preserves_signature]

private def affineColumn (z : V) : N := Fin.snoc z 1

private def normalizeColumn (x : N) : V := fun i => x i.castSucc / x last

private theorem affineColumn_normalize {x : N} (hx : x last ≠ 0) :
    affineColumn (normalizeColumn x) = (x last)⁻¹ • x := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [affineColumn, Pi.smul_apply, smul_eq_mul, hx]
  · simp [affineColumn, normalizeColumn, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

private theorem normalizeColumn_smul {x : N} {a : ℂ} (ha : a ≠ 0) :
    normalizeColumn (a • x) = normalizeColumn x := by
  funext i
  simp only [normalizeColumn, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ha]

private theorem last_ne_zero_of_negative {x : N} (hx : (harrisColumnPairing x x).re < 0) :
    x last ≠ 0 := by
  intro h
  rw [pairing_self, Complex.ofReal_re, h, Complex.normSq_zero, sub_zero] at hx
  exact (not_lt_of_ge (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _)) hx

private theorem normalizeColumn_mem {x : N} (hx : (harrisColumnPairing x x).re < 0) :
    normalizeColumn x ∈ harrisNegativeBallSet r := by
  have ht := last_ne_zero_of_negative hx
  rw [pairing_self, Complex.ofReal_re, sub_neg] at hx
  change (∑ i : Fin r, Complex.normSq (x i.castSucc / x last)) < 1
  simp_rw [Complex.normSq_div, ← Finset.sum_div]
  exact (div_lt_one (Complex.normSq_pos.mpr ht)).mpr hx

private theorem affineColumn_negative (z : HarrisNegativeBall r) :
    (harrisColumnPairing (affineColumn z.val) (affineColumn z.val)).re < 0 := by
  rw [pairing_self, Complex.ofReal_re]
  simpa only [affineColumn, Fin.snoc_castSucc, Fin.snoc_last, Complex.normSq_one, sub_neg,
    harrisNegativeBallSet, Set.mem_ofPred_eq] using z.property

/-- The fractional map on the ambient matrix and affine coordinate spaces. -/
def harrisBallCoordinates (p : A × V) : V :=
  normalizeColumn (p.1 *ᵥ affineColumn p.2)

/-- The open fractional chart where the resulting last coordinate is nonzero. -/
def harrisBallCoordinateDomain (r : ℕ) :
    Set (Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ × (Fin r → ℂ)) :=
  {p | (p.1 *ᵥ affineColumn p.2) (Fin.last r) ≠ 0}

private theorem contDiff_affineColumn : ContDiff ℝ ∞ (affineColumn : V → N) := by
  apply contDiff_pi.mpr
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [affineColumn, Fin.snoc_last] using
      (contDiff_const : ContDiff ℝ ∞ (fun _ : V => (1 : ℂ)))
  · simpa only [affineColumn, Fin.snoc_castSucc] using
      (contDiff_apply ℝ (fun _ : Fin r => ℂ) j : ContDiff ℝ ∞ fun z : V => z j)

private theorem contDiff_mul_affineColumn (i : Fin (r + 1)) :
    ContDiff ℝ ∞ (fun p : A × V => (p.1 *ᵥ affineColumn p.2) i) := by
  simp only [Matrix.mulVec, dotProduct]
  apply ContDiff.sum
  intro j _
  let e : A →L[ℝ] ℂ := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
  have ha : ContDiff ℝ ∞ (fun x : N => x j) := contDiff_apply ℝ (fun _ : Fin (r + 1) => ℂ) j
  exact (e.contDiff.comp contDiff_fst).mul ((ha.comp contDiff_affineColumn).comp contDiff_snd)

/-- Nonvanishing of the last coordinate is an open condition. -/
theorem isOpen_harrisBallCoordinateDomain : IsOpen (harrisBallCoordinateDomain r) :=
  (isOpen_compl_singleton : IsOpen ({(0 : ℂ)}ᶜ : Set ℂ)).preimage
    (contDiff_mul_affineColumn last).continuous

/-- The matrix action is smooth on the entire fractional chart. -/
theorem contDiffOn_harrisBallCoordinates :
    ContDiffOn ℝ ∞ (harrisBallCoordinates : A × V → V) (harrisBallCoordinateDomain r) := by
  apply contDiffOn_pi.mpr
  intro i
  simp only [harrisBallCoordinates, normalizeColumn, div_eq_mul_inv]
  exact (contDiff_mul_affineColumn i.castSucc).contDiffOn.mul
    ((contDiff_mul_affineColumn last).contDiffOn.fun_inv fun _ hp => hp)

/-- Fractional linear action of the distinguished factor on the negative-line ball. -/
def harrisBallAction (g : G) (z : HarrisNegativeBall r) : HarrisNegativeBall r :=
  ⟨normalizeColumn (harrisUnitaryMatrix g d *ᵥ affineColumn z.val),
    normalizeColumn_mem (by rw [pairing_mulVec]; exact affineColumn_negative z)⟩

omit [Fintype I] in
/-- The actual matrix and ball point always lie in the fractional chart. -/
theorem harrisBallAction_mem_coordinateDomain (g : G) (z : HarrisNegativeBall r) :
    (harrisUnitaryMatrix g d, z.val) ∈ harrisBallCoordinateDomain r := by
  show (harrisUnitaryMatrix g d *ᵥ affineColumn z.val) (Fin.last r) ≠ 0
  exact last_ne_zero_of_negative (by rw [pairing_mulVec]; exact affineColumn_negative z)

instance harrisBallMulAction : MulAction G (HarrisNegativeBall r) where
  smul := harrisBallAction
  one_smul z := by
    apply Subtype.ext
    funext j
    change normalizeColumn ((1 : A) *ᵥ affineColumn z.val) j = z.val j
    simp [affineColumn, normalizeColumn]
  mul_smul g h z := by
    apply Subtype.ext
    let y := harrisUnitaryMatrix h d *ᵥ affineColumn z.val
    have hy : y last ≠ 0 := last_ne_zero_of_negative (by
      change (harrisColumnPairing
        (harrisUnitaryMatrix h d *ᵥ affineColumn z.val)
        (harrisUnitaryMatrix h d *ᵥ affineColumn z.val)).re < 0
      rw [pairing_mulVec]
      exact affineColumn_negative z)
    change normalizeColumn
        ((harrisUnitaryMatrix g d * harrisUnitaryMatrix h d) *ᵥ affineColumn z.val) =
      normalizeColumn (harrisUnitaryMatrix g d *ᵥ affineColumn (normalizeColumn y))
    rw [affineColumn_normalize hy, mulVec_smul, normalizeColumn_smul (inv_ne_zero hy),
      mulVec_mulVec]

omit [Fintype I] in
/-- The actual action on the ball has the smooth fractional coordinate formula. -/
theorem harrisBall_smul_val (g : G) (z : HarrisNegativeBall r) :
    (g • z).val = harrisBallCoordinates (harrisUnitaryMatrix g d, z.val) := rfl

/-- The jointly continuous action supplied by the ball coordinates. -/
theorem continuous_harrisBallAction :
    Continuous (fun p : G × HarrisNegativeBall r => p.1 • p.2) := by
  apply Continuous.subtype_mk
  change Continuous (fun p : G × HarrisNegativeBall r =>
    harrisBallCoordinates (harrisUnitaryMatrix p.1 d, p.2.val))
  have hg : Continuous (fun g : G => harrisUnitaryMatrix g d) :=
    (continuous_apply d).comp (Langlands.LinearLieGroup.continuous_val_val G)
  exact contDiffOn_harrisBallCoordinates.continuousOn.comp_continuous
    ((hg.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
    (fun p => harrisBallAction_mem_coordinateDomain p.1 p.2)

private theorem affineColumn_origin : affineColumn (harrisBallOrigin r).val = Pi.single last 1 := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [affineColumn]
  · simp [affineColumn, harrisBallOrigin]

omit [Fintype I] in
/-- A point lies in the compact subgroup exactly when its distinguished component commutes with
the signature matrix. -/
theorem mem_harrisUnitaryCompact_iff_commute {g : G} : g ∈ K ↔
    harrisUnitaryMatrix g d * J = J * harrisUnitaryMatrix g d := by
  constructor
  · intro hg
    exact harrisKInfinity_commute (r + 1) I d hg
  · intro hg
    exact mem_harrisKInfinity_of_commute d (by rw [Nat.add_sub_cancel]; exact hg)

omit [Fintype I] in
/-- The actual Harris compact subgroup stabilizes the origin, and conversely. -/
theorem harrisUnitaryCompact_eq_ballStabilizer :
    K = MulAction.stabilizer G (harrisBallOrigin r) := by
  ext g
  rw [MulAction.mem_stabilizer_iff, mem_harrisUnitaryCompact_iff_commute]
  let a := harrisUnitaryMatrix g d
  have ha (j : Fin r) : (g • harrisBallOrigin r).val j = a j.castSucc last / a last last := by
    change normalizeColumn (a *ᵥ affineColumn (harrisBallOrigin r).val) j = _
    rw [affineColumn_origin]
    simp only [normalizeColumn, mulVec_single_one, Matrix.col_apply]
  have hd : a last last ≠ 0 := by
    have h := last_ne_zero_of_negative (x := a *ᵥ affineColumn (harrisBallOrigin r).val) (by
      rw [pairing_mulVec]
      exact affineColumn_negative (harrisBallOrigin r))
    simpa only [affineColumn_origin, mulVec_single_one, Matrix.col_apply] using h
  constructor
  · intro h
    apply Subtype.ext
    funext j
    have he := congrFun₂ h j.castSucc last
    change (a * J) j.castSucc last = (J * a) j.castSucc last at he
    simp only [signatureMatrix, mul_diagonal, diagonal_mul, Fin.val_castSucc, Fin.val_last,
      lt_irrefl, ite_false, j.isLt, ite_true, mul_neg, mul_one, one_mul] at he
    have hz : a j.castSucc last = 0 := by linear_combination (-1 / 2 : ℂ) * he
    change (g • harrisBallOrigin r).val j = 0
    rw [ha, hz, zero_div]
  · intro hg
    have hcol (i : Fin r) : a i.castSucc last = 0 := by
      have he := congrArg (fun z : HarrisNegativeBall r => z.val i) hg
      rw [ha] at he
      exact (div_eq_zero_iff.mp he).resolve_right hd
    have hrow (i : Fin r) : a last i.castSucc = 0 := by
      have he := congrFun₂ (harrisUnitaryMatrix_preserves_signature g) i.castSucc last
      change (star a * J * a) i.castSucc last = J i.castSucc last at he
      have hJ : J i.castSucc last = 0 := Matrix.diagonal_apply_ne _ (Fin.castSucc_ne_last i)
      rw [hJ, Matrix.mul_apply, Fin.sum_univ_castSucc] at he
      simp only [hcol, mul_zero, Finset.sum_const_zero, zero_add] at he
      have h2 : (star a * J) i.castSucc last = -star (a last i.castSucc) := by
        simp [signatureMatrix, Matrix.mul_diagonal, Matrix.star_apply]
      rw [h2] at he
      have hz := (mul_eq_zero.mp he).resolve_right hd
      simpa only [neg_eq_zero, star_eq_zero] using hz
    change a * J = J * a
    ext i j
    rw [signatureMatrix, mul_diagonal, diagonal_mul]
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp
      · simp [hrow]
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp [hcol]
      · simp [i'.isLt, j'.isLt]

/-- Fractional linear maps compose in the chart. -/
theorem harrisBallCoordinates_mul {a b : A} {z : V} (h : (a, z) ∈ harrisBallCoordinateDomain r) :
    harrisBallCoordinates (b * a, z) = harrisBallCoordinates (b, harrisBallCoordinates (a, z)) := by
  have hy : (a *ᵥ affineColumn z) last ≠ 0 := h
  change normalizeColumn ((b * a) *ᵥ affineColumn z) =
    normalizeColumn (b *ᵥ affineColumn (normalizeColumn (a *ᵥ affineColumn z)))
  rw [affineColumn_normalize hy, mulVec_smul, normalizeColumn_smul (inv_ne_zero hy), mulVec_mulVec]

/-- The image of the origin under a matrix is its normalized last column. -/
theorem harrisBallCoordinates_zero_apply (a : A) (j : Fin r) :
    harrisBallCoordinates (a, (0 : V)) j = a j.castSucc last / a last last := by
  change normalizeColumn (a *ᵥ affineColumn (harrisBallOrigin r).val) j = _
  rw [affineColumn_origin]
  simp only [normalizeColumn, mulVec_single_one, Matrix.col_apply]

/-- A matrix and the origin lie in the chart exactly when the last diagonal entry is nonzero. -/
theorem mem_harrisBallCoordinateDomain_zero {a : A} :
    (a, (0 : V)) ∈ harrisBallCoordinateDomain r ↔ a last last ≠ 0 := by
  change (a *ᵥ affineColumn (harrisBallOrigin r).val) last ≠ 0 ↔ _
  rw [affineColumn_origin, mulVec_single_one, Matrix.col_apply]

private def reflectionRankOne (v : N) : A := vecMulVec v (star v ᵥ* J)

private theorem reflectionRankOne_mul (v : N) :
    reflectionRankOne v * reflectionRankOne v = harrisColumnPairing v v • reflectionRankOne v := by
  rw [reflectionRankOne, vecMulVec_mul_vecMulVec]
  ext i j
  simp only [vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  rw [← dotProduct_mulVec]
  unfold harrisColumnPairing
  ring

private theorem reflectionRankOne_signature (v : N) :
    signatureAdjoint (r + 1) r (reflectionRankOne v) = reflectionRankOne v := by
  change J * star (reflectionRankOne v) * J = reflectionRankOne v
  ext i j
  simp only [signatureMatrix, diagonal_mul, mul_diagonal, Matrix.star_apply, reflectionRankOne,
    vecMulVec_apply, vecMul_diagonal, Pi.star_apply]
  change sign i * star (v j * (star (v i) * sign i)) * sign j =
    v i * (star (v j) * sign j)
  have hs : star (sign i) = sign i := by unfold sign; split_ifs <;> simp
  have hsq : sign i * sign i = 1 := by unfold sign; split_ifs <;> norm_num
  simp only [star_mul, star_star, hs]
  calc
    _ = (sign i * sign i) * (v i * (star (v j) * sign j)) := by ring
    _ = _ := by rw [hsq, one_mul]

private def reflection (v : N) : A :=
  1 - (2 / harrisColumnPairing v v) • reflectionRankOne v

private theorem reflection_sq (v : N) (hv : harrisColumnPairing v v ≠ 0) :
    reflection v * reflection v = 1 := by
  let c := (2 : ℂ) / harrisColumnPairing v v
  let P := reflectionRankOne v
  change (1 - c • P) * (1 - c • P) = 1
  calc
    (1 - c • P) * (1 - c • P) =
        1 + (c * c * harrisColumnPairing v v - (c + c)) • P := by
      simp only [sub_mul, mul_sub, mul_one, one_mul, Matrix.smul_mul, Matrix.mul_smul, P,
        reflectionRankOne_mul, smul_smul]
      module
    _ = 1 := by
      have h : c * c * harrisColumnPairing v v - (c + c) = 0 := by
        dsimp only [c]
        field_simp
        ring
      rw [h, zero_smul, add_zero]

private theorem reflection_signature (v : N)
    (hv : star (harrisColumnPairing v v) = harrisColumnPairing v v) :
    signatureAdjoint (r + 1) r (reflection v) = reflection v := by
  let adj := signatureAdjoint (r + 1) r
  have hsmul (c : ℂ) (X : A) : adj (c • X) = star c • adj X := by
    change J * star (c • X) * J = star c • (J * star X * J)
    rw [star_smul, Matrix.mul_smul, Matrix.smul_mul]
  change adj (1 - (2 / harrisColumnPairing v v) • reflectionRankOne v) = _
  rw [map_sub adj.linear]
  change adj 1 - adj ((2 / harrisColumnPairing v v) • reflectionRankOne v) = _
  rw [adj.apply_one, hsmul, reflectionRankOne_signature, star_div₀, star_ofNat, hv]
  rfl

private def height (z : V) : ℝ := Real.sqrt (1 - ∑ i, Complex.normSq (z i))

private theorem height_pos (z : HarrisNegativeBall r) : 0 < height z.val :=
  Real.sqrt_pos.2 (sub_pos.mpr z.property)

private def reflectionColumn (z : V) : N := Fin.snoc z (1 + (height z : ℂ))

private theorem pairing_reflectionColumn (z : HarrisNegativeBall r) :
    harrisColumnPairing (reflectionColumn z.val) (reflectionColumn z.val) =
      -(2 * (height z.val : ℂ) * (1 + (height z.val : ℂ))) := by
  have hh : height z.val ^ 2 = 1 - ∑ i, Complex.normSq (z.val i) :=
    Real.sq_sqrt (sub_nonneg.mpr z.property.le)
  rw [pairing_self]
  simp only [reflectionColumn, Fin.snoc_castSucc, Fin.snoc_last, ← Complex.ofReal_one,
    ← Complex.ofReal_add, Complex.normSq_ofReal]
  push_cast
  have hr : (∑ i, Complex.normSq (z.val i)) - (1 + height z.val) * (1 + height z.val) =
      -(2 * height z.val * (1 + height z.val)) := by
    nlinarith only [hh]
  exact_mod_cast hr

private theorem height_ne_zero (z : HarrisNegativeBall r) : (height z.val : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (height_pos z).ne'

private theorem one_add_height_ne_zero (z : HarrisNegativeBall r) :
    (1 + (height z.val : ℂ)) ≠ 0 := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_add]
  exact Complex.ofReal_ne_zero.mpr (by linarith [height_pos z])

private theorem pairing_reflectionColumn_ne_zero (z : HarrisNegativeBall r) :
    harrisColumnPairing (reflectionColumn z.val) (reflectionColumn z.val) ≠ 0 := by
  rw [pairing_reflectionColumn]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) (height_ne_zero z))
    (one_add_height_ne_zero z))

private def reflectionUnit (z : HarrisNegativeBall r) : Aˣ :=
  ⟨reflection (reflectionColumn z.val), reflection (reflectionColumn z.val),
    reflection_sq _ (pairing_reflectionColumn_ne_zero z),
    reflection_sq _ (pairing_reflectionColumn_ne_zero z)⟩

variable (I d) in
/-- A lift of `[z : 1]` to the actual product group, using a signature reflection at the
distinguished index and identity matrices at the other indices. -/
def harrisBallSection (z : HarrisNegativeBall r) : G := by
  let u := MulEquiv.piUnits.symm fun i : I => if i = d then reflectionUnit z else 1
  refine ⟨u, (σ).mem_unitary_iff u |>.mpr ?_⟩
  funext i
  change (↑(if i = d then reflectionUnit z else (1 : Aˣ)) : A) *
    signatureAdjoint (r + 1) (if i = d then (r + 1) - 1 else r + 1)
      (↑(if i = d then reflectionUnit z else (1 : Aˣ)) : A) = 1
  by_cases hi : i = d
  · rw [ite_eq_left hi, ite_eq_left hi, Nat.succ_sub_one]
    change reflection (reflectionColumn z.val) *
      signatureAdjoint (r + 1) r (reflection (reflectionColumn z.val)) = 1
    rw [reflection_signature _ (by rw [pairing_reflectionColumn]; simp),
      reflection_sq _ (pairing_reflectionColumn_ne_zero z)]
  · simp [hi]

omit [Fintype I] in
@[simp]
private theorem harrisBallSection_matrix (z : HarrisNegativeBall r) (i : I) :
    harrisUnitaryMatrix (harrisBallSection I d z) i =
      if i = d then reflection (reflectionColumn z.val) else 1 := by
  have h : harrisUnitaryMatrix (harrisBallSection I d z) i =
      ((if i = d then reflectionUnit z else 1 : Aˣ) : A) := rfl
  rw [h]
  split_ifs <;> rfl

private theorem reflection_lastColumn (z : HarrisNegativeBall r) :
    reflection (reflectionColumn z.val) *ᵥ Pi.single last 1 =
      (-(height z.val : ℂ)⁻¹) • affineColumn z.val := by
  have hcl : reflectionColumn z.val last = 1 + (height z.val : ℂ) := Fin.snoc_last _ _
  have hJ : (star (reflectionColumn z.val) ᵥ* J) last = -(1 + (height z.val : ℂ)) := by
    rw [signatureMatrix, vecMul_diagonal, Pi.star_apply, hcl]
    simp only [Fin.val_last, lt_irrefl, ite_false, mul_neg, mul_one, star_add, star_one,
      Complex.star_def, Complex.conj_ofReal]
  have hcoef (u : ℂ) : 2 / harrisColumnPairing (reflectionColumn z.val) (reflectionColumn z.val) *
      (u * -(1 + (height z.val : ℂ))) = u * (height z.val : ℂ)⁻¹ := by
    rw [pairing_reflectionColumn]
    field_simp [height_ne_zero z, one_add_height_ne_zero z]
  funext i
  rw [mulVec_single_one, Matrix.col_apply]
  simp only [reflection, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, reflectionRankOne,
    vecMulVec_apply, hJ, hcoef, Pi.smul_apply]
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Matrix.one_apply_eq, hcl]
    simp only [affineColumn, Fin.snoc_last, mul_one]
    field_simp [height_ne_zero z]
    ring
  · rw [Matrix.one_apply_ne (Fin.castSucc_ne_last j)]
    simp only [affineColumn, reflectionColumn, Fin.snoc_castSucc]
    ring

omit [Fintype I] in
/-- Every point of the open ball is obtained by the action of its lift on the origin. -/
@[simp]
theorem harrisBallSection_smul_origin (z : HarrisNegativeBall r) :
    harrisBallSection I d z • harrisBallOrigin r = z := by
  apply Subtype.ext
  change normalizeColumn (harrisUnitaryMatrix (harrisBallSection I d z) d *ᵥ
    affineColumn (harrisBallOrigin r).val) = z.val
  rw [harrisBallSection_matrix, ite_eq_left rfl, affineColumn_origin, reflection_lastColumn,
    normalizeColumn_smul (neg_ne_zero.mpr (inv_ne_zero (height_ne_zero z)))]
  funext i
  simp [normalizeColumn, affineColumn]

/-- The affine matrix formula for the section before restriction to the ball. -/
def harrisBallSectionMatrices (I : Type) [DecidableEq I] (d : I) (z : V) : I → A :=
  fun i => if i = d then reflection (reflectionColumn z) else 1

omit [Fintype I] in
/-- On the ball, the matrices of the section are given by the affine formula. -/
theorem harrisUnitaryMatrix_harrisBallSection (z : HarrisNegativeBall r) :
    harrisUnitaryMatrix (harrisBallSection I d z) = harrisBallSectionMatrices I d z.val :=
  funext (harrisBallSection_matrix z)

private theorem contDiff_height : ContDiffOn ℝ ∞ (height : V → ℝ) (harrisNegativeBallSet r) := by
  have hs : ContDiff ℝ ∞ (fun z : V => ∑ i, Complex.normSq (z i)) := by
    apply ContDiff.sum
    intro i _
    have h : ContDiff ℝ ∞ (fun w : ℂ => Complex.normSq w) := by
      simp only [Complex.normSq_apply]
      exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
        (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
    exact h.comp (contDiff_apply ℝ (fun _ : Fin r => ℂ) i)
  exact (contDiff_const.sub hs).contDiffOn.sqrt fun z hz => (sub_pos.mpr hz).ne'

private theorem contDiffOn_reflectionColumn :
    ContDiffOn ℝ ∞ (reflectionColumn : V → N) (harrisNegativeBallSet r) := by
  apply contDiffOn_pi.mpr
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [reflectionColumn, Fin.snoc_last]
    exact contDiffOn_const.add (Complex.ofRealCLM.contDiff.comp_contDiffOn contDiff_height)
  · simp only [reflectionColumn, Fin.snoc_castSucc]
    exact (contDiff_apply ℝ (fun _ : Fin r => ℂ) j).contDiffOn

/-- The actual section has smooth ambient matrix coordinates on the open ball. -/
theorem contDiffOn_harrisBallSectionMatrices :
    ContDiffOn ℝ ∞ (harrisBallSectionMatrices I d : V → I → A) (harrisNegativeBallSet r) := by
  apply contDiffOn_pi.mpr
  intro i
  by_cases hi : i = d
  · simp only [harrisBallSectionMatrices, ite_eq_left hi, reflection]
    let c := reflectionColumn (r := r)
    have hJ : ContDiffOn ℝ ∞ (fun z => J *ᵥ c z) (harrisNegativeBallSet r) :=
      (((Matrix.mulVecLin J).restrictScalars ℝ).toContinuousLinearMap.contDiff).comp_contDiffOn
        contDiffOn_reflectionColumn
    have hq : ContDiffOn ℝ ∞ (fun z => harrisColumnPairing (c z) (c z))
        (harrisNegativeBallSet r) := by
      simp only [harrisColumnPairing, dotProduct, Pi.star_apply]
      exact ContDiffOn.sum fun j _ =>
        (Complex.conjCLE.contDiff.comp_contDiffOn
          (contDiffOn_pi.mp contDiffOn_reflectionColumn j)).mul (contDiffOn_pi.mp hJ j)
    have hcoeff : ContDiffOn ℝ ∞ (fun z => 2 / harrisColumnPairing (c z) (c z))
        (harrisNegativeBallSet r) := by
      simp only [div_eq_mul_inv]
      exact contDiffOn_const.mul (hq.fun_inv fun z hz => pairing_reflectionColumn_ne_zero ⟨z, hz⟩)
    have hP : ContDiffOn ℝ ∞ (fun z => reflectionRankOne (c z)) (harrisNegativeBallSet r) := by
      let e : N → (Fin (r + 1) → ℂ) → A := fun x y => Matrix.of (fun i j => x i * y j)
      let ofEntries : (Fin (r + 1) → Fin (r + 1) → ℂ) →L[ℝ] A :=
        LinearMap.toContinuousLinearMap
          { toFun := Matrix.of, map_add' _ _ := rfl, map_smul' _ _ := rfl }
      change ContDiffOn ℝ ∞ (fun z => ofEntries (fun i j => c z i * (star (c z) ᵥ* J) j))
        (harrisNegativeBallSet r)
      apply ofEntries.contDiff.comp_contDiffOn
      apply contDiffOn_pi.mpr
      intro a
      apply contDiffOn_pi.mpr
      intro b
      simp only [signatureMatrix, vecMul_diagonal, Pi.star_apply]
      exact (contDiffOn_pi.mp contDiffOn_reflectionColumn a).mul
        ((Complex.conjCLE.contDiff.comp_contDiffOn
          (contDiffOn_pi.mp contDiffOn_reflectionColumn b)).mul contDiffOn_const)
    exact contDiffOn_const.sub (hcoeff.smul hP)
  · simp only [harrisBallSectionMatrices, ite_eq_right hi]
    exact contDiffOn_const

/-- The lift of the negative-line coordinates varies continuously in the actual group. -/
theorem continuous_harrisBallSection :
    Continuous (harrisBallSection I d : HarrisNegativeBall r → G) := by
  have hval : Continuous
      (fun z : HarrisNegativeBall r => harrisUnitaryMatrix (harrisBallSection I d z)) := by
    simp_rw [harrisUnitaryMatrix_harrisBallSection]
    exact contDiffOn_harrisBallSectionMatrices.continuousOn.comp_continuous
      continuous_subtype_val (fun z => z.property)
  have hinv : (fun z : HarrisNegativeBall r =>
      ((((harrisBallSection I d z : G) : (I → A)ˣ)⁻¹ : (I → A)ˣ) : I → A)) =
      fun z => harrisUnitaryMatrix (harrisBallSection I d z) := by
    funext z i
    change ((if i = d then reflectionUnit z else 1 : Aˣ)⁻¹ : Aˣ).val =
      ((if i = d then reflectionUnit z else 1 : Aˣ) : A)
    split_ifs
    · rfl
    · simp
  apply Continuous.subtype_mk
  refine Units.continuous_iff.mpr ⟨hval, ?_⟩
  exact (congrArg Continuous hinv).mpr hval

/-- The actual norm-one quotient by the compact stabilizer is the open negative-line ball. -/
def harrisUnitaryDomainHomeomorph : HarrisUnitaryDomain (r + 1) I d ≃ₜ HarrisNegativeBall r := by
  let b := harrisBallOrigin r
  have hwd (g h : G) (hgh : g⁻¹ * h ∈ K) : g • b = h • b := by
    rw [harrisUnitaryCompact_eq_ballStabilizer, MulAction.mem_stabilizer_iff] at hgh
    calc g • b = g • ((g⁻¹ * h) • b) := by rw [hgh]
      _ = h • b := by rw [smul_smul, mul_inv_cancel_left]
  let f : HarrisUnitaryDomain (r + 1) I d → HarrisNegativeBall r :=
    Quotient.lift (fun g : G => g • b) (fun g h hgh => hwd g h (QuotientGroup.leftRel_apply.mp hgh))
  let s : HarrisNegativeBall r → HarrisUnitaryDomain (r + 1) I d :=
    fun z => QuotientGroup.mk (harrisBallSection I d z)
  have hleft : Function.LeftInverse s f := by
    intro y
    induction y using QuotientGroup.induction_on with
    | H g =>
      apply QuotientGroup.eq.mpr
      show (harrisBallSection I d (g • b))⁻¹ * g ∈ K
      rw [harrisUnitaryCompact_eq_ballStabilizer, MulAction.mem_stabilizer_iff, mul_smul]
      have hh : harrisBallSection I d (g • b) • b = g • b := harrisBallSection_smul_origin _
      calc (harrisBallSection I d (g • b))⁻¹ • g • b =
          (harrisBallSection I d (g • b))⁻¹ • harrisBallSection I d (g • b) • b := by rw [hh]
        _ = b := inv_smul_smul _ _
  have hright : Function.RightInverse s f := fun z => harrisBallSection_smul_origin z
  have hf : Continuous f :=
    Continuous.quotient_lift (continuous_harrisBallAction.comp
      (continuous_id.prodMk continuous_const)) _
  have hs : Continuous s := QuotientGroup.continuous_mk.comp continuous_harrisBallSection
  exact
    { toFun := f
      invFun := s
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hf
      continuous_invFun := hs }

end Langlands.Shimura
