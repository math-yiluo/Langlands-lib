import Langlands.Representation.NormalizedIntertwining.Archimedean.ShiftedIntegralNonvanishing

/-!
# Real inversion cell flag minors

Trailing rows of the compact factor give polynomial multipliers on the flag.
On the inversion cell their Gram determinants realize exponent shifts.
-/

noncomputable section

open Matrix
open scoped Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric

set_option backward.isDefEq.respectTransparency false

variable {N : ℕ} (B : BlockShape N) (σ : Equiv.Perm (Fin B.length))

private abbrev pivotColumns (r : ℕ) :=
  {j : Fin N // r ≤ (B.indexEquiv.symm ((B.blockPermutation σ⁻¹).symm j)).1.val}

private def pivotRows (r : ℕ) : pivotColumns B σ r ≃ tailRows B r :=
  Equiv.subtypeEquivOfSubtype (p := fun i => r ≤ (B.indexEquiv.symm i).1.val)
    (B.blockPermutation σ⁻¹).symm

private def pivotMinor (r : ℕ) (X : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (pivotColumns B σ r) (pivotColumns B σ r) ℝ :=
  X.submatrix (fun j => (pivotRows B σ r j).val) Subtype.val

private theorem parabolic_entry_eq_zero (p : B.parabolic ℝ) {a b : Fin N}
    (h : blockIndex B b < blockIndex B a) : p.val.val a b = 0 := by
  have hz := (B.mem_parabolic_iff ℝ p.val).mp p.property
    (blockIndex B a) (blockIndex B b) (B.indexEquiv.symm a).2 (B.indexEquiv.symm b).2 h
  change p.val.val (B.indexEquiv (B.indexEquiv.symm a))
    (B.indexEquiv (B.indexEquiv.symm b)) = 0 at hz
  simpa only [Equiv.apply_symm_apply] using hz

private theorem pivotMinor_mul_parabolic (r : ℕ) (p : B.parabolic ℝ)
    (X : Matrix (Fin N) (Fin N) ℝ) :
    pivotMinor B σ r (p.val.val * X) =
      (p.val.val.submatrix (fun j => (pivotRows B σ r j).val)
        (fun j => (pivotRows B σ r j).val)) * pivotMinor B σ r X := by
  ext i j
  let a := (pivotRows B σ r i).val
  change (∑ k : Fin N, p.val.val a k * X k j.val) =
    ∑ k : pivotColumns B σ r,
      p.val.val a (pivotRows B σ r k).val * X (pivotRows B σ r k).val j.val
  rw [(pivotRows B σ r).sum_comp (fun k : tailRows B r => p.val.val a k.val * X k.val j.val),
    ← Finset.sum_subtype (p := fun k : Fin N => r ≤ (B.indexEquiv.symm k).1.val)
      (Finset.univ.filter fun k => r ≤ (B.indexEquiv.symm k).1.val) (fun k => by simp)
      (fun k => p.val.val a k * X k j.val)]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro k _ hk
  have hki : blockIndex B k < blockIndex B a := by
    have ha : r ≤ (blockIndex B a).val := (pivotRows B σ r i).property
    have hk' : ¬r ≤ (blockIndex B k).val := fun h =>
      hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    change (blockIndex B k).val < (blockIndex B a).val
    exact lt_of_lt_of_le (Nat.lt_of_not_ge hk') ha
  rw [parabolic_entry_eq_zero B p hki, zero_mul]

private theorem inversionRadical_unitriangular (x : InversionCoordinates B σ → ℝ) :
    (inversionRadical ℝ B σ x).val.IsUpperTriangular ∧
      ∀ a, (inversionRadical ℝ B σ x).val a a = 1 := by
  let C := permutedShape B σ
  let X : C.RadicalCoordinates ℝ := fun ij a b =>
    if h : σ⁻¹ ij.1.2 < σ⁻¹ ij.1.1 then x ⟨⟨ij, h⟩, (a, b)⟩ else 0
  change (C.radicalMatrix ℝ X).val.IsUpperTriangular ∧
    ∀ a, (C.radicalMatrix ℝ X).val a a = 1
  constructor
  · intro a b hab
    obtain ⟨⟨i, u⟩, rfl⟩ := C.indexEquiv.surjective a
    obtain ⟨⟨j, v⟩, rfl⟩ := C.indexEquiv.surjective b
    change C.index j v < C.index i u at hab
    change (C.radicalMatrix ℝ X).val (C.index i u) (C.index j v) = 0
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (hab.not_gt (C.index_lt_index_of_block_lt hij u v)).elim
    · rw [C.radicalMatrix_apply_same, ite_eq_right]
      exact fun he => hab.ne (congrArg (C.index i) he.symm)
    · exact C.radicalMatrix_apply_lower ℝ X hji u v
  · intro a
    obtain ⟨⟨i, u⟩, rfl⟩ := C.indexEquiv.surjective a
    exact (C.radicalMatrix_apply_same ℝ X i u u).trans (ite_eq_left rfl)

private theorem inv_titsLift_mul_apply (τ : Equiv.Perm (Fin N))
    (n : GeneralLinear N ℝ) (i j : Fin N) :
    ((titsLift ℝ τ)⁻¹ * n).val i j = (-1 : ℝ) ^ titsExponent τ i * n.val (τ i) j := by
  rw [titsLift, _root_.mul_inv_rev, mul_assoc]
  have hsign : (titsSign ℝ τ)⁻¹ = titsSign ℝ τ := rfl
  rw [hsign, Units.val_mul]
  change (Matrix.diagonal (fun k => (-1 : ℝ) ^ titsExponent τ k) *
    ((permutation N ℝ τ)⁻¹ * n).val) i j = _
  rw [Matrix.diagonal_mul]
  change (-1 : ℝ) ^ titsExponent τ i * ((permutation N ℝ τ)⁻¹ * n) i j = _
  rw [permutation_inv, permutation_mul_entry, inv_inv]

private theorem pivotMinor_inversion_det_sq (r : ℕ) (x : InversionCoordinates B σ → ℝ) :
    (pivotMinor B σ r ((weylRepresentative ℝ B σ)⁻¹ * inversionRadical ℝ B σ x).val).det ^ 2 =
      1 := by
  let τ := B.blockPermutation σ⁻¹
  let n := inversionRadical ℝ B σ x
  let A := pivotMinor B σ r ((titsLift ℝ τ)⁻¹ * n).val
  have hA (i j : pivotColumns B σ r) :
      A i j = (-1 : ℝ) ^ titsExponent τ (τ.symm i.val) * n.val i.val j.val := by
    change ((titsLift ℝ τ)⁻¹ * n).val (τ.symm i.val) j.val = _
    rw [inv_titsLift_mul_apply, Equiv.apply_symm_apply]
  obtain ⟨htri, hdiag⟩ := inversionRadical_unitriangular B σ x
  have hAtri : A.IsUpperTriangular := by
    intro i j hij
    rw [hA, htri (show j.val < i.val from hij), mul_zero]
  change A.det ^ 2 = 1
  rw [Matrix.det_of_isUpperTriangular hAtri, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [hA, hdiag, mul_one, ← pow_mul, mul_comm _ 2, pow_mul]
  norm_num

private theorem pivotMinor_compact_det_sq (κ : LeviTensor.CompactFactor ℝ N)
    (r : ℕ) (x : InversionCoordinates B σ → ℝ) (g : GeneralLinear N ℝ) :
    (pivotMinor B σ r (κ.toFun (inversionIntegralArgument σ x g) * g.inv)).det ^ 2 =
      (tailGram B r (inversionIntegralArgument σ x g))⁻¹ := by
  let h := inversionIntegralArgument σ x g
  let k := κ.part h
  let p := κ.parabolicPart B h
  let e := pivotRows B σ r
  have hpk : (p : GeneralLinear N ℝ) * k = h := κ.parabolicPart_mul_part B h
  have hdiv : ((weylRepresentative ℝ B σ)⁻¹ * inversionRadical ℝ B σ x).val =
      p.val.val * (κ.toFun h * g.inv) := by
    rw [← Matrix.mul_assoc, ← κ.part_val, ← Units.val_mul, hpk]
    change ((weylRepresentative ℝ B σ)⁻¹ * inversionRadical ℝ B σ x).val =
      (((weylRepresentative ℝ B σ)⁻¹ * inversionRadical ℝ B σ x * g) * g⁻¹).val
    rw [mul_inv_cancel_right]
  have hdet := pivotMinor_inversion_det_sq B σ r x
  rw [hdiv, pivotMinor_mul_parabolic, Matrix.det_mul, mul_pow] at hdet
  have hgram : tailGram B r h = (p.val.val.submatrix (fun j => (e j).val)
      (fun j => (e j).val)).det ^ 2 := by
    rw [← hpk, tailGram_parabolic_mul_unitary B r p ⟨k, κ.part_mem h⟩, RCLike.normSq_to_real,
      sq, ← Matrix.det_submatrix_equiv_self e]
    rfl
  rw [← hgram] at hdet
  exact eq_inv_of_mul_eq_one_right hdet

private theorem submatrix_tailFlagGram (r : ℕ) (X : Matrix (Fin N) (Fin N) ℝ) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin B.length => r ≤ i.val), flagGram B X i).submatrix
        (Subtype.val : pivotColumns B σ r → Fin N) Subtype.val =
      (pivotMinor B σ r X)ᵀ * pivotMinor B σ r X := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.sum_apply, flagGram_apply, star_trivial,
    Matrix.mul_apply, Matrix.transpose_apply, pivotMinor]
  rw [Finset.sum_comm, (pivotRows B σ r).sum_comp
    (fun k : tailRows B r => X k.val i.val * X k.val j.val),
    ← Finset.sum_subtype (p := fun k : Fin N => r ≤ (B.indexEquiv.symm k).1.val)
      (Finset.univ.filter fun k => r ≤ (B.indexEquiv.symm k).1.val) (fun k => by simp)
      (fun k => X k i.val * X k j.val),
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  simp [mul_ite, ite_mul, Finset.mem_filter, blockIndex]

/-- The Gram determinant on the pivot columns for the cut at `r`, expressed as a
polynomial in the real flag coordinates after right multiplication by `Y`. -/
def inversionFlagMinorPolynomial (r : ℕ) (Y : Matrix (Fin N) (Fin N) ℝ) :
    MvPolynomial (FlagIndex B) ℂ :=
  let C := Y.map (fun x => MvPolynomial.C (Complex.ofReal x))
  let G : Matrix (Fin N) (Fin N) (MvPolynomial (FlagIndex B) ℂ) :=
    Matrix.of fun a b => ∑ i ∈ Finset.univ.filter (fun i : Fin B.length => r ≤ i.val),
      MvPolynomial.X ((i, a, b), false)
  ((Cᵀ * G * C).submatrix (Subtype.val : pivotColumns B σ r → Fin N) Subtype.val).det

private theorem flagPolynomial_inversionFlagMinorPolynomial (κ : LeviTensor.CompactFactor ℝ N)
    (r : ℕ) (Y : Matrix (Fin N) (Fin N) ℝ) (h : GeneralLinear N ℝ) :
    κ.flagPolynomial B (inversionFlagMinorPolynomial B σ r Y) h =
      Complex.ofReal ((pivotMinor B σ r (κ.toFun h * Y)).det ^ 2) := by
  let X := κ.toFun h
  let G := ∑ i ∈ Finset.univ.filter (fun i : Fin B.length => r ≤ i.val), flagGram B X i
  have hG : Yᵀ * G * Y =
      ∑ i ∈ Finset.univ.filter (fun i : Fin B.length => r ≤ i.val), flagGram B (X * Y) i := by
    simp only [G, Matrix.mul_sum, Matrix.sum_mul, flagGram_mul_right,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  have hdet : ((Yᵀ * G * Y).submatrix
      (Subtype.val : pivotColumns B σ r → Fin N) Subtype.val).det =
      (pivotMinor B σ r (X * Y)).det ^ 2 := by
    rw [hG, submatrix_tailFlagGram B σ r, Matrix.det_mul, Matrix.det_transpose, sq]
  rw [← hdet]
  unfold LeviTensor.CompactFactor.flagPolynomial inversionFlagMinorPolynomial
  rw [RingHom.map_det, show Complex.ofReal = Complex.ofRealHom from rfl, RingHom.map_det]
  congr 1
  ext i j
  simp [RingHom.mapMatrix_apply, Matrix.mul_apply, Matrix.sum_apply, flagCoordinate, G, X,
    Complex.ofReal_sum, Complex.ofReal_mul]

/-- The polynomial attached to the cut at `r` has the reciprocal trailing Gram
determinant as its value on the translated inversion cell. -/
theorem flagPolynomial_inversionFlagMinorPolynomial_apply_cell
    (κ : LeviTensor.CompactFactor ℝ N) (r : ℕ)
    (x : InversionCoordinates B σ → ℝ) (g : GeneralLinear N ℝ) :
    κ.flagPolynomial B (inversionFlagMinorPolynomial B σ r g.inv)
        (inversionIntegralArgument σ x g) =
      (Complex.ofReal (tailGram B r (inversionIntegralArgument σ x g)))⁻¹ := by
  rw [flagPolynomial_inversionFlagMinorPolynomial, pivotMinor_compact_det_sq, Complex.ofReal_inv]

/-- Equally spaced real exponent shifts are given on the inversion cell by products
of real flag-minor polynomials. -/
theorem hasInversionWeightMultipliers_neg_two_mul_index (ℓ : ℕ) :
    HasInversionWeightMultipliers (F := ℝ) B σ (fun i => -(2 * (ℓ : ℂ) * (i.val : ℂ))) := by
  intro g
  let κ := LeviTensor.realCompactFactor N
  let P := ∏ i : Fin B.length, (inversionFlagMinorPolynomial B σ (i.val + 1) g.inv) ^ ℓ
  refine ⟨κ.flagPolynomial B P, κ.contMDiff_flagPolynomial B P,
    fun p hp h => κ.flagPolynomial_mul_left B P hp h,
    κ.isTranslateFinite_flagPolynomial B P, ?_⟩
  intro x
  rw [exponentWeight_neg_two_mul_index]
  unfold LeviTensor.CompactFactor.flagPolynomial
  simp only [P, map_prod, map_pow]
  apply Finset.prod_congr rfl
  intro i _
  exact congrArg (· ^ ℓ) (flagPolynomial_inversionFlagMinorPolynomial_apply_cell B σ κ
    (i.val + 1) x g)

end Langlands.NormalizedIntertwining.Archimedean
