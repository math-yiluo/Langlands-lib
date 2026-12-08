import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviDerivative
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactRestriction
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # Gram determinants for the archimedean compact picture -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear Langlands.Archimedean
open scoped Manifold ContDiff Matrix Matrix.Norms.Operator NNReal

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] {N : ℕ} (B : BlockShape N)

private abbrev blockIndex (i : Fin N) : Fin B.length := (B.indexEquiv.symm i).1

/-- The row indices in blocks at or beyond `r`. -/
abbrev tailRows (r : ℕ) := {i : Fin N // r ≤ (blockIndex B i).val}

private def paddedTail (r : ℕ) (X : Matrix (Fin N) (Fin N) F) : Matrix (Fin N) (Fin N) F :=
  Matrix.of fun i j =>
    if r ≤ (blockIndex B i).val ∧ r ≤ (blockIndex B j).val then X i j
    else (1 : Matrix (Fin N) (Fin N) F) i j

private theorem paddedTail_one (r : ℕ) :
    paddedTail B r (1 : Matrix (Fin N) (Fin N) F) = 1 := by
  ext i j
  simp [paddedTail]

private theorem paddedTail_conjTranspose (r : ℕ) (X : Matrix (Fin N) (Fin N) F) :
    paddedTail B r Xᴴ = (paddedTail B r X)ᴴ := by
  ext i j
  by_cases hi : r ≤ (blockIndex B i).val <;> by_cases hj : r ≤ (blockIndex B j).val <;>
    simp [paddedTail, hi, hj, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]

private theorem paddedTail_mul (r : ℕ) {p : GeneralLinear N F} (hp : p ∈ B.parabolic F)
    (X : Matrix (Fin N) (Fin N) F) :
    paddedTail B r (p.val * X) = paddedTail B r p.val * paddedTail B r X := by
  ext i j
  by_cases hi : r ≤ (blockIndex B i).val
  · by_cases hj : r ≤ (blockIndex B j).val
    · simp only [paddedTail, Matrix.of_apply, hi, hj, and_self, ite_true, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : r ≤ (blockIndex B k).val
      · simp [hk]
      · have hk' : (blockIndex B k).val < (blockIndex B i).val := lt_of_lt_of_le (lt_of_not_ge hk) hi
        have hzero : p.val i k = 0 := by
          have h := (B.mem_parabolic_iff F p).mp hp (blockIndex B i) (blockIndex B k)
            (B.indexEquiv.symm i).2 (B.indexEquiv.symm k).2 hk'
          change p.val (B.indexEquiv (B.indexEquiv.symm i))
            (B.indexEquiv (B.indexEquiv.symm k)) = 0 at h
          simpa only [Equiv.apply_symm_apply] using h
        have hne : k ≠ j := by
          rintro rfl
          exact hk hj
        simp [hk, hzero, Matrix.one_apply, hne]
    · have hcol : ∀ k, paddedTail B r X k j = (1 : Matrix (Fin N) (Fin N) F) k j := by
        intro k
        simp [paddedTail, hj]
      rw [Matrix.mul_apply]
      simp only [hcol]
      rw [← Matrix.mul_apply, Matrix.mul_one]
      simp [paddedTail, hj]
  · have hrow : ∀ k, paddedTail B r p.val i k = (1 : Matrix (Fin N) (Fin N) F) i k := by
      intro k
      simp [paddedTail, hi]
    rw [Matrix.mul_apply]
    simp only [hrow]
    rw [← Matrix.mul_apply, Matrix.one_mul]
    simp [paddedTail, hi]

private theorem isUnit_paddedTail (r : ℕ) {p : GeneralLinear N F} (hp : p ∈ B.parabolic F) :
    IsUnit (paddedTail B r p.val) := by
  refine ⟨⟨paddedTail B r p.val, paddedTail B r p.inv, ?_, ?_⟩, rfl⟩
  · rw [← paddedTail_mul B r hp, p.val_inv, paddedTail_one]
  · have hp' : p⁻¹ ∈ B.parabolic F := (B.parabolic F).inv_mem hp
    change paddedTail B r (p⁻¹ : GeneralLinear N F).val * paddedTail B r p.val = 1
    rw [← paddedTail_mul B r hp', ← Units.val_mul, inv_mul_cancel, Units.val_one,
      paddedTail_one]

/-- The determinant of the Gram matrix on the rows in blocks `r` and above, padded by
identity on the earlier rows and columns. -/
def tailGram (r : ℕ) (g : GeneralLinear N F) : F :=
  (paddedTail B r (g.val * g.valᴴ)).det

private theorem tailGram_mul_parabolic (r : ℕ) {p : GeneralLinear N F} (hp : p ∈ B.parabolic F)
    (g : GeneralLinear N F) :
    tailGram B r (p * g) =
      (RCLike.normSq (paddedTail B r p.val).det : F) * tailGram B r g := by
  have hpad : paddedTail B r (g.val * g.valᴴ * p.valᴴ) =
      paddedTail B r (g.val * g.valᴴ) * (paddedTail B r p.val)ᴴ := by
    simpa only [← paddedTail_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose (paddedTail_mul B r hp ((g.val * g.valᴴ)ᴴ))
  unfold tailGram
  rw [Units.val_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc, paddedTail_mul B r hp,
    ← Matrix.mul_assoc g.val, hpad, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
  rw [← mul_assoc, mul_right_comm, RCLike.star_def, RCLike.mul_conj, RCLike.normSq_eq_def',
    RCLike.ofReal_pow]

private theorem tailGram_mul_unitary (r : ℕ) (g : GeneralLinear N F) (k : unitaryCompact F N) :
    tailGram B r (g * k.1) = tailGram B r g := by
  have hk : k.1.val * k.1.valᴴ = 1 :=
    Unitary.mul_star_self_of_mem (show k.1.val ∈ Matrix.unitaryGroup (Fin N) F from k.2)
  unfold tailGram
  rw [Units.val_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc k.1.val,
    hk, Matrix.one_mul]

private theorem tailGram_one (r : ℕ) : tailGram B r (1 : GeneralLinear N F) = 1 := by
  simp [tailGram, paddedTail_one]

/-- On a parabolic times unitary factorization, the trailing Gram determinant is the
squared absolute value of the trailing principal minor of the parabolic factor. -/
theorem tailGram_parabolic_mul_unitary (r : ℕ) (p : B.parabolic F) (k : unitaryCompact F N) :
    tailGram B r (p.val * k.val) =
      (RCLike.normSq (p.val.val.submatrix (Subtype.val : tailRows B r → Fin N)
        Subtype.val).det : F) := by
  let s := Finset.univ.filter fun i : Fin N => r ≤ (blockIndex B i).val
  have hs (i : Fin N) : i ∈ s ↔ r ≤ (blockIndex B i).val := by simp [s]
  let e : (s : Type) ≃ tailRows B r := Equiv.subtypeEquivRight hs
  have hrows : paddedTail B r p.val.val =
      Matrix.of (s.piecewise (paddedTail B r p.val.val).row (1 : Matrix (Fin N) (Fin N) F).row) := by
    ext i j
    by_cases hi : r ≤ (blockIndex B i).val
    · simp [Finset.piecewise, hs, hi]
    · simp [paddedTail, Finset.piecewise, hs, hi]
  have hminor : (paddedTail B r p.val.val).det =
      (p.val.val.submatrix (Subtype.val : tailRows B r → Fin N) Subtype.val).det := by
    rw [← Matrix.det_submatrix_equiv_self e, hrows, Matrix.det_piecewise_one_eq_submatrix_det]
    congr 1
    ext i j
    have hi := (hs i.val).mp i.property
    have hj := (hs j.val).mp j.property
    simp [paddedTail, hi, hj, e]
  rw [tailGram_mul_unitary]
  simpa only [mul_one, tailGram_one, hminor] using
    tailGram_mul_parabolic B r p.property 1

private theorem tailGram_pos (r : ℕ) (g : GeneralLinear N F) :
    0 < RCLike.re (tailGram B r g) := by
  obtain ⟨b, κ, hb, hbu, hκ, hg⟩ :=
    Langlands.LinearAlgebra.TriangularUnitary.exists_upperTriangular_mul_unitary g.val g.isUnit
  let k : unitaryCompact F N := ⟨Unitary.toUnits ⟨κ, hκ⟩, by exact hκ⟩
  have he : g = hbu.unit * k.1 := Units.ext hg
  have hp := B.mem_parabolic_of_isUpperTriangular hbu.unit hb
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_paddedTail B r hp)
  have hGram : tailGram B r hbu.unit = (RCLike.normSq (paddedTail B r hbu.unit.val).det : F) := by
    simpa only [mul_one, tailGram_one] using tailGram_mul_parabolic B r hp 1
  rw [he, tailGram_mul_unitary, hGram, RCLike.ofReal_re]
  exact RCLike.normSq_pos.mpr hd.ne_zero

private theorem blockIndex_index (i : Fin B.length) (a : Fin (B.size i)) :
    blockIndex B (B.index i a) = i := by
  change (B.indexEquiv.symm (B.indexEquiv ⟨i, a⟩)).1 = i
  rw [Equiv.symm_apply_apply]

private def blockFiberEquiv (i : Fin B.length) :
    Fin (B.size i) ≃ {j : Fin N // blockIndex B j = i} :=
  Equiv.ofBijective (fun a => ⟨B.index i a, blockIndex_index B i a⟩) <| by
    constructor
    · intro a b h
      exact (B.index i).injective (congrArg Subtype.val h)
    · intro ⟨j, hj⟩
      cases h : B.indexEquiv.symm j with
      | mk i' a =>
        have he : i' = i := by simpa [blockIndex, h] using hj
        subst i'
        refine ⟨a, Subtype.ext ?_⟩
        change B.indexEquiv ⟨i, a⟩ = j
        rw [← h, Equiv.apply_symm_apply]

private def tailDet (r : ℕ) (m : B.Levi F) : F :=
  ∏ i : Fin B.length, if r ≤ i.val then (m i).val.det else 1

private theorem det_paddedTail (r : ℕ) (p : B.parabolic F) :
    (paddedTail B r p.val.val).det = tailDet B r (B.leviProjection F p) := by
  have htri : (paddedTail B r p.val.val).BlockTriangular (blockIndex B) := by
    intro i j hij
    have hne : i ≠ j := by
      rintro rfl
      exact (lt_irrefl _ hij)
    have hzero := (B.mem_parabolic_iff F p.val).mp p.property (blockIndex B i) (blockIndex B j)
      (B.indexEquiv.symm i).2 (B.indexEquiv.symm j).2 hij
    change p.val.val (B.indexEquiv (B.indexEquiv.symm i))
      (B.indexEquiv (B.indexEquiv.symm j)) = 0 at hzero
    simp only [Equiv.apply_symm_apply] at hzero
    simp [paddedTail, hzero, Matrix.one_apply, hne]
  rw [htri.det_fintype, tailDet]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Matrix.det_submatrix_equiv_self (blockFiberEquiv B i)]
  by_cases hi : r ≤ i.val
  · rw [ite_eq_left hi]
    congr 1
    ext a b
    change paddedTail B r p.val.val (B.index i a) (B.index i b) =
      p.val.val (B.index i a) (B.index i b)
    simp [paddedTail, blockIndex_index, hi]
  · rw [ite_eq_right hi, ← Matrix.det_one (n := Fin (B.size i)) (R := F)]
    congr 1
    ext a b
    change paddedTail B r p.val.val (B.index i a) (B.index i b) =
      (1 : Matrix (Fin (B.size i)) (Fin (B.size i)) F) a b
    simp [paddedTail, blockIndex_index, hi, Matrix.one_apply]

private theorem tailDet_succ (m : B.Levi F) (i : Fin B.length) :
    tailDet B i.val m = (m i).val.det * tailDet B (i.val + 1) m := by
  unfold tailDet
  rw [← Finset.mul_prod_erase Finset.univ
    (fun j : Fin B.length => if i.val ≤ j.val then (m j).val.det else 1)
    (Finset.mem_univ i)]
  simp only [le_rfl, ite_true]
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ
    (fun j : Fin B.length => if i.val + 1 ≤ j.val then (m j).val.det else 1)
    (Finset.mem_univ i)]
  simp only [Nat.not_succ_le_self, ite_false, one_mul]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hne : j.val ≠ i.val := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
  have hle : i.val ≤ j.val ↔ i.val + 1 ≤ j.val := by omega
  simp only [hle]

private def logTail (r : ℕ) (g : GeneralLinear N F) : ℝ :=
  Real.log (RCLike.re (tailGram B r g))

private theorem logTail_mul_parabolic (r : ℕ) (p : B.parabolic F) (g : GeneralLinear N F) :
    logTail B r (p.val * g) =
      Real.log (RCLike.normSq (tailDet B r (B.leviProjection F p))) + logTail B r g := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_paddedTail B r p.property)
  unfold logTail
  rw [tailGram_mul_parabolic B r p.property, RCLike.re_ofReal_mul,
    Real.log_mul (RCLike.normSq_pos.mpr hd.ne_zero).ne' (tailGram_pos B r g).ne',
    det_paddedTail]

private def blockLogWeight (i : Fin B.length) (g : GeneralLinear N F) : ℝ :=
  ((Module.finrank ℝ F : ℝ) / 2) * (logTail B i.val g - logTail B (i.val + 1) g)

private theorem blockLogWeight_mul_parabolic (i : Fin B.length) (p : B.parabolic F)
    (g : GeneralLinear N F) :
    blockLogWeight B i (p.val * g) =
      Real.log (((normalizedDeterminantAbs F (B.size i) (B.leviProjection F p i) :
        ℝ≥0ˣ) : ℝ≥0) : ℝ) + blockLogWeight B i g := by
  let m := B.leviProjection F p
  have hdet : (m i).val.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (m i).isUnit).ne_zero
  have htail : tailDet B (i.val + 1) m ≠ 0 := by
    rw [← det_paddedTail B _ p]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_paddedTail B _ p.property)).ne_zero
  unfold blockLogWeight
  rw [logTail_mul_parabolic, logTail_mul_parabolic, tailDet_succ,
    RCLike.normSq_mul, Real.log_mul (RCLike.normSq_pos.mpr hdet).ne'
      (RCLike.normSq_pos.mpr htail).ne', normalizedDeterminantAbs_apply,
    RCLike.normSq_eq_def', Real.log_pow, Real.log_pow]
  ring

private def exponentCharacter (d : Fin B.length → ℂ) (m : B.Levi F) : ℂ :=
  ∏ i, ((((normalizedDeterminantAbs F (B.size i) (m i) : ℝ≥0ˣ) : ℝ≥0) : ℝ) : ℂ) ^ d i

/-- The change-of-exponent multiplier giving the same restriction to the unitary subgroup. -/
def exponentWeight (d : Fin B.length → ℂ) (g : GeneralLinear N F) : ℂ :=
  Complex.exp (∑ i, (blockLogWeight B i g : ℂ) * d i)

private theorem sum_index_mul_sub (L : ℕ → ℂ) (m : ℕ) :
    (∑ i : Fin m, (i.val : ℂ) * (L i.val - L (i.val + 1))) =
      (∑ i : Fin m, L (i.val + 1)) - (m : ℂ) * L m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ, ih]
    ring

/-- In the real compact picture, equally spaced nonpositive exponents give a product
of inverse powers of the trailing Gram determinants. -/
theorem exponentWeight_neg_two_mul_index (ℓ : ℕ) (g : GeneralLinear N ℝ) :
    exponentWeight B (fun i => -(2 * (ℓ : ℂ) * (i.val : ℂ))) g =
      ∏ i : Fin B.length, (Complex.ofReal (tailGram B (i.val + 1) g))⁻¹ ^ ℓ := by
  have hlast : logTail B B.length g = 0 := by
    have hpad : paddedTail B B.length (g.val * g.valᴴ) = 1 := by
      ext i j
      simp [paddedTail, Nat.not_le_of_lt (blockIndex B i).isLt]
    change Real.log (paddedTail B B.length (g.val * g.valᴴ)).det = 0
    rw [hpad, Matrix.det_one, Real.log_one]
  have hexp : (∑ i : Fin B.length, (blockLogWeight B i g : ℂ) *
      -(2 * (ℓ : ℂ) * (i.val : ℂ))) =
      ∑ i : Fin B.length, -((ℓ : ℂ) * (logTail B (i.val + 1) g : ℂ)) := by
    calc
      _ = -(ℓ : ℂ) * (∑ i : Fin B.length, (i.val : ℂ) *
          ((logTail B i.val g : ℂ) - (logTail B (i.val + 1) g : ℂ))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [blockLogWeight, Module.finrank_self, Nat.cast_one, Complex.ofReal_mul,
          Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
        ring
      _ = _ := by
        rw [sum_index_mul_sub (fun r => (logTail B r g : ℂ)), hlast,
          Complex.ofReal_zero, mul_zero, sub_zero, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => neg_mul _ _
  rw [exponentWeight, hexp, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Complex.exp_neg, Complex.exp_nat_mul, logTail]
  have hp : 0 < tailGram B (i.val + 1) g := tailGram_pos B (i.val + 1) g
  change (Complex.exp ((Real.log (tailGram B (i.val + 1) g) : ℝ) : ℂ) ^ ℓ)⁻¹ = _
  rw [← Complex.ofReal_exp, Real.exp_log hp, inv_pow]

private theorem normalizedDeterminantAbs_pos {n : ℕ} (g : GeneralLinear n F) :
    0 < (((normalizedDeterminantAbs F n g : ℝ≥0ˣ) : ℝ≥0) : ℝ) := by
  rw [normalizedDeterminantAbs_apply]
  exact pow_pos (norm_pos_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero) _

private theorem exponentWeight_mul_parabolic (d : Fin B.length → ℂ) (p : B.parabolic F)
    (g : GeneralLinear N F) :
    exponentWeight B d (p.val * g) =
      exponentCharacter B d (B.leviProjection F p) * exponentWeight B d g := by
  unfold exponentWeight exponentCharacter
  simp only [blockLogWeight_mul_parabolic, Complex.ofReal_add, add_mul, Finset.sum_add_distrib,
    Complex.exp_add]
  congr 1
  rw [Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hp := normalizedDeterminantAbs_pos (B.leviProjection F p i)
  rw [Complex.ofReal_log hp.le, Complex.cpow_def_of_ne_zero (mod_cast hp.ne')]

@[simp] theorem exponentWeight_mul_unitary (d : Fin B.length → ℂ) (g : GeneralLinear N F)
    (k : unitaryCompact F N) :
    exponentWeight B d (g * k.1) = exponentWeight B d g := by
  simp only [exponentWeight, blockLogWeight, logTail, tailGram_mul_unitary]

@[simp] theorem exponentWeight_unitary (d : Fin B.length → ℂ) (k : unitaryCompact F N) :
    exponentWeight B d k.1 = 1 := by
  rw [← one_mul (k.1), exponentWeight_mul_unitary]
  simp [exponentWeight, blockLogWeight, logTail, tailGram_one]

private theorem contDiff_tailGram (r : ℕ) :
    ContDiff ℝ ∞ (fun X : Matrix (Fin N) (Fin N) F => (paddedTail B r (X * Xᴴ)).det) := by
  have hentry (i j : Fin N) : ContDiff ℝ ∞ (fun X : Matrix (Fin N) (Fin N) F => X i j) :=
    (Matrix.entryLinearMap ℝ F i j).toContinuousLinearMap.contDiff
  have hgram (i j : Fin N) :
      ContDiff ℝ ∞ (fun X : Matrix (Fin N) (Fin N) F => paddedTail B r (X * Xᴴ) i j) := by
    simp only [paddedTail, Matrix.of_apply]
    split_ifs
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine ContDiff.sum fun k _ => (hentry i k).mul ?_
      simpa only [Function.comp_def, RCLike.conjCLE_apply, ← RCLike.star_def] using
        ((RCLike.conjCLE : F ≃L[ℝ] F).contDiff.comp (hentry j k))
    · exact contDiff_const
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hgram (σ i) i)

theorem contMDiff_exponentWeight (d : Fin B.length → ℂ) :
    ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (exponentWeight B d : GeneralLinear N F → ℂ) := by
  let logAt (r : ℕ) (X : Matrix (Fin N) (Fin N) F) :=
    Real.log (RCLike.re ((paddedTail B r (X * Xᴴ)).det))
  have hlog (r : ℕ) : ContDiffOn ℝ ∞ (logAt r) {X | IsUnit X} := by
    intro X hX
    have hu : IsUnit X := hX
    have hp := tailGram_pos B r hu.unit
    unfold tailGram at hp
    rw [hu.unit_spec] at hp
    exact ((Real.contDiffAt_log.mpr hp.ne').comp X
      ((RCLike.reCLM.contDiff.comp (contDiff_tailGram B r)).contDiffAt)).contDiffWithinAt
  refine contMDiff_of_contDiffOn (ψ := fun X => Complex.exp (∑ i : Fin B.length,
    ((Module.finrank ℝ F : ℝ) / 2 * (logAt i.val X - logAt (i.val + 1) X) : ℝ) * d i))
    ?_ (fun _ => rfl)
  refine Complex.contDiff_exp.comp_contDiffOn (ContDiffOn.sum fun i _ => ?_)
  exact (Complex.ofRealCLM.contDiff.comp_contDiffOn
    (contDiffOn_const.mul ((hlog i.val).sub (hlog (i.val + 1))))).mul contDiffOn_const

private theorem inducingCharacter_shift (s t : Fin B.length → ℂ) (m : B.Levi F) :
    inducingCharacter B t m = exponentCharacter B (t - s) m * inducingCharacter B s m := by
  unfold inducingCharacter exponentCharacter
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hp := normalizedDeterminantAbs_pos (m i)
  rw [← Complex.cpow_add _ _ (mod_cast hp.ne')]
  congr 1
  simp only [Pi.sub_apply]
  ring

private theorem contMDiff_mul_functions {w f : GeneralLinear N F → ℂ}
    (hw : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ w)
    (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f) :
    ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (w * f) :=
  (contDiff_mul : ContDiff ℝ ∞ (fun z : ℂ × ℂ => z.1 * z.2)).contMDiff.comp
    (hw.prodMk_space hf)

theorem rightDerivative_mul_functions {w f : GeneralLinear N F → ℂ}
    (hw : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ w)
    (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f)
    (X : Matrix (Fin N) (Fin N) F) :
    rightDerivative (matrixModel F N) X (w * f) =
      rightDerivative (matrixModel F N) X w * f + w * rightDerivative (matrixModel F N) X f :=
  funext (LeviTensor.rightDerivative_mul hw hf X)

private def HasWeight (d : Fin B.length → ℂ) (w : GeneralLinear N F → ℂ) : Prop :=
  ∀ (p : B.parabolic F) g,
    w (p.val * g) = exponentCharacter B d (B.leviProjection F p) * w g

private theorem slice_weighted {s t : Fin B.length → ℂ} {w : GeneralLinear N F → ℂ}
    (hw : HasWeight B (t - s) w) (f : GeneralLinear N F → ℂ) (g : GeneralLinear N F) :
    slice B t (w * f) g = w g • slice B s f g := by
  funext m
  have hw' := hw (B.leviInParabolic F m) g
  simp only [B.leviInParabolic_val, B.leviProjection_section] at hw'
  have hc : exponentCharacter B (t - s) m ≠ 0 := by
    intro he
    have ht := inducingCharacter_shift B s t m
    rw [he, zero_mul] at ht
    exact inducingCharacter_ne_zero (B := B) t m ht
  simp only [slice, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, hw',
    inducingCharacter_shift B s t m]
  field_simp [hc, inducingCharacter_ne_zero (B := B) s m]

private theorem weighted_mem_covariantFunctions {π : Blocks F B} {s t : Fin B.length → ℂ}
    {w f : GeneralLinear N F → ℂ} (hw : HasWeight B (t - s) w)
    (hf : f ∈ covariantFunctions π s) : w * f ∈ covariantFunctions π t := by
  refine ⟨?_, fun g => ?_⟩
  · intro u hu g
    have hf' := hf.1 u hu g
    obtain ⟨p, hp, rfl⟩ := hu
    have hp' : B.leviProjection F p = 1 := hp
    change w (p.val * g) * f (p.val * g) = w g * f g
    change f (p.val * g) = f g at hf'
    rw [hw p g, hf', hp']
    simp [exponentCharacter]
  · rw [slice_weighted B hw]
    exact (leviProduct π).smul_mem _ (hf.2 g)

private theorem iteratedRightDerivative_weighted_mem {π : Blocks F B} {s t : Fin B.length → ℂ}
    (Xs : List (Matrix (Fin N) (Fin N) F)) {w f : GeneralLinear N F → ℂ}
    (hws : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ w)
    (hw : HasWeight B (t - s) w) (hf : f ∈ inducedSpace π s) :
    iteratedRightDerivative F Xs (w * f) ∈ covariantFunctions π t := by
  induction Xs using List.reverseRecOn generalizing w f with
  | nil => exact weighted_mem_covariantFunctions B hw (hf.2 [])
  | append_singleton Xs X ih =>
    rw [iteratedRightDerivative_append]
    change iteratedRightDerivative F Xs (rightDerivative (matrixModel F N) X (w * f)) ∈
      covariantFunctions π t
    rw [rightDerivative_mul_functions hws hf.1]
    have hwd := contMDiff_rightDerivative hws X
    have hfd := rightDerivative_mem_inducedSpace hf X
    rw [iteratedRightDerivative_add (contMDiff_mul_functions hwd hf.1)
      (contMDiff_mul_functions hws hfd.1)]
    exact (covariantFunctions π t).add_mem
      (ih hwd (fun p => rightDerivative_mul_left_of_eq hws (hw p) X) hf) (ih hws hw hfd)

private def multiplyWeight (d : Fin B.length → ℂ) :
    (GeneralLinear N F → ℂ) →ₗ[ℂ] (GeneralLinear N F → ℂ) where
  toFun f := exponentWeight B d * f
  map_add' f h := by ext g; exact mul_add _ _ _
  map_smul' c f := by ext g; exact mul_left_comm _ _ _

private theorem multiplyWeight_mem {π : Blocks F B} {s t : Fin B.length → ℂ}
    (f : inducedKFinite π s) :
    multiplyWeight B (t - s) f.val ∈ inducedKFinite π t := by
  have hws := contMDiff_exponentWeight (F := F) B (t - s)
  have hw : HasWeight (F := F) B (t - s) (exponentWeight B (t - s)) :=
    exponentWeight_mul_parabolic B (t - s)
  refine ⟨⟨contMDiff_mul_functions hws f.2.1.1,
    fun Xs => iteratedRightDerivative_weighted_mem B Xs hws hw f.2.1⟩, ?_⟩
  let ρ := Whittaker.rightTranslation ℂ (GeneralLinear N F)
  let W := Submodule.span ℂ (Set.range fun k : unitaryCompact F N => ρ k.val f.val)
  let : FiniteDimensional ℂ W := (mem_kFiniteVectors_iff _ _ _).mp f.2.2
  apply (mem_kFiniteVectors_iff _ _ _).mpr
  refine Submodule.finiteDimensional_of_le (S₂ := W.map (multiplyWeight B (t - s))) ?_
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨k, rfl⟩
  refine ⟨ρ k.val f.val, Submodule.subset_span ⟨k, rfl⟩, ?_⟩
  funext g
  change exponentWeight B (t - s) g * f.val (g * k.val) =
    exponentWeight B (t - s) (g * k.val) * f.val (g * k.val)
  rw [exponentWeight_mul_unitary]

/-- Changing the inducing exponents while keeping the compact restriction fixed. -/
def changeExponents (π : Blocks F B) (s t : Fin B.length → ℂ) :
    inducedKFinite π s →ₗ[ℂ] inducedKFinite π t :=
  ((multiplyWeight B (t - s)).comp (inducedKFinite π s).subtype).codRestrict _
    (multiplyWeight_mem B)

@[simp] theorem compactRestriction_changeExponents (π : Blocks F B)
    (s t : Fin B.length → ℂ) (f : inducedKFinite π s) :
    compactRestriction (changeExponents B π s t f) = compactRestriction f := by
  funext k
  change slice B t (exponentWeight B (t - s) * f.val) k.val = slice B s f.val k.val
  rw [slice_weighted B (exponentWeight_mul_parabolic B _), exponentWeight_unitary, one_smul]

end Langlands.NormalizedIntertwining.Archimedean
