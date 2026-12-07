import Langlands.Representation.GLHighestWeight.DeterminantTwist

/-! # Placewise scalar matrices in the highest weight model

See the paired Markdown.
-/

noncomputable section

open MvPolynomial
open scoped Matrix

set_option autoImplicit false

namespace Langlands.Representation.GLHighestWeight

variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}

/-- The column weight that counts the variables at the place `i₀`. -/
def placeWeight (i₀ : I) : I → Fin n → ℤ := fun i _ => if i = i₀ then 1 else 0

/-- The degree of `hwPoly e` in the variables at the place `i₀`. -/
def hwPlaceDegree (e : I → Fin n → ℕ) (i₀ : I) : ℤ :=
  ∑ m : Fin n, e i₀ m • ∑ _c : Fin (m + 1), (1 : ℤ)

section Field

variable (L : Type*) [Field L] (e : I → Fin n → ℕ)

theorem isWeightedHomogeneous_hwPoly_place (i₀ : I) :
    IsWeightedHomogeneous (colWeight (placeWeight i₀)) (hwPoly L e) (hwPlaceDegree e i₀) := by
  convert isWeightedHomogeneous_hwPoly (k := L) (placeWeight i₀) e using 1
  rw [Fintype.sum_eq_single i₀ fun i hi => by simp [placeWeight, hi]]
  simp [hwPlaceDegree, placeWeight]

/-- Every element of the Lie span is homogeneous of degree `hwPlaceDegree e i₀` in the
variables at the place `i₀`. -/
theorem isWeightedHomogeneous_place_of_mem_lieSpan (i₀ : I) {p : MvPolynomial (Var I n) L}
    (hp : p ∈ lieSpan L e) :
    IsWeightedHomogeneous (colWeight (placeWeight i₀)) p (hwPlaceDegree e i₀) := by
  rw [← mem_weightedHomogeneousSubmodule]
  refine lieSpan_le (L := L) (e := e) ?_ ?_ hp
  · rw [mem_weightedHomogeneousSubmodule]
    exact isWeightedHomogeneous_hwPoly_place L e i₀
  · intro Z q hq
    rw [der_eq_sum_unit, derivation_sum_apply]
    refine Submodule.sum_mem _ fun v _ => ?_
    rw [Derivation.smul_apply]
    refine Submodule.smul_mem _ _ ?_
    rw [mem_weightedHomogeneousSubmodule] at hq ⊢
    have := isWeightedHomogeneous_der_unit _ hq v.1 v.2.1 v.2.2
    simpa only [placeWeight, add_sub_cancel_right] using this

end Field

section Evaluation

variable {S : Type*} [CommRing S] [Algebra ℚ S] (e : I → Fin n → ℕ)

omit [DecidableEq I] [Algebra ℚ S] in
/-- Substituting placewise scalar matrices multiplies a monomial by the corresponding product
of powers. -/
theorem subst_pi_smul_one_monomial (s : I → S) (d : Var I n →₀ ℕ) (r : S) :
    subst (fun i => s i • (1 : Matrix (Fin n) (Fin n) S)) (monomial d r) =
      (d.prod fun v k => s v.1 ^ k) • monomial d r := by
  induction d using Finsupp.induction generalizing r with
  | zero => simp
  | single_add v k d _ _ ih =>
    obtain ⟨i, a, c⟩ := v
    rw [monomial_single_add, map_mul, map_pow, ih, subst_X,
      Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun (x : Var I n) (k : ℕ) => s x.1 ^ k) (pow_zero _)]
    rw [Finset.sum_eq_single c]
    · simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        MvPolynomial.smul_eq_C_mul]
      rw [mul_pow, ← C_pow, C_mul]
      ring
    · intro a' _ ha'
      simp [ha']
    · simp

omit [Algebra ℚ S] in
/-- Substituting placewise scalar matrices `s i • 1` multiplies a polynomial that is
homogeneous of degree `D i` in the variables at each place `i` by `∏ i, s i ^ D i`. -/
theorem subst_piScalar_of_isWeightedHomogeneous (s : I → S)
    {q : MvPolynomial (Var I n) S} {D : I → ℤ}
    (hq : ∀ i, IsWeightedHomogeneous (colWeight (placeWeight (n := n) i)) q (D i)) :
    subst (fun i => s i • (1 : Matrix (Fin n) (Fin n) S)) q = (∏ i, s i ^ (D i).toNat) • q := by
  rw [q.as_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [subst_pi_smul_one_monomial]
  congr 1
  have hdeg (i : I) : (D i).toNat = ∑ v ∈ d.support, if v.1 = i then d v else 0 := by
    have h := hq i (mem_support_iff.mp hd)
    have hw : Finsupp.weight (colWeight (placeWeight (n := n) i)) d =
        ∑ v ∈ d.support, ((if v.1 = i then d v else 0 : ℕ) : ℤ) := by
      simp only [Finsupp.weight_apply, Finsupp.sum, colWeight, placeWeight]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> simp
    rw [h, ← Nat.cast_sum] at hw
    rw [hw, Int.toNat_natCast]
  simp_rw [hdeg, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm, Finsupp.prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Fintype.prod_eq_single v.1 fun i hi => by simp [Ne.symm hi]]
  simp

/-- Placewise scalar matrices `s i • 1` act in the polynomial model by the scalar
`∏ i, s i ^ hwPlaceDegree e i`. -/
theorem hwEval_piScalar (s : I → S) :
    hwEval e (fun i => s i • (1 : Matrix (Fin n) (Fin n) S)) =
      (∏ i, s i ^ (hwPlaceDegree e i).toNat) • 1 := by
  ext j l
  have key := subst_basisPolyS e (fun i => s i • (1 : Matrix (Fin n) (Fin n) S)) l
  have hhom (i : I) : IsWeightedHomogeneous (colWeight (placeWeight i)) (basisPolyS e S l)
      (hwPlaceDegree e i) := by
    have h := isWeightedHomogeneous_place_of_mem_lieSpan ℚ e i (basisPoly_mem e l)
    intro d hd
    rw [basisPolyS, coeff_map] at hd
    exact h (fun h0 => hd (by rw [h0, map_zero]))
  rw [subst_piScalar_of_isWeightedHomogeneous s hhom] at key
  have h1 : (∏ i, s i ^ (hwPlaceDegree e i).toNat) • basisPolyS e S l =
      ∑ j, ((∏ i, s i ^ (hwPlaceDegree e i).toNat) •
        (1 : Matrix (Fin (hwDim e)) (Fin (hwDim e)) S)) j l • basisPolyS e S j := by
    simp [Matrix.one_apply, Matrix.smul_apply]
  rw [h1] at key
  exact (congrFun (eq_of_sum_eq e _ _ key) j).symm

variable (c : I → ℤ)

/-- The exponent by which a scalar at the place `i₀` acts in the determinant-twisted model. -/
def hwTwistPlaceDegree (i₀ : I) : ℤ := (hwPlaceDegree e i₀).toNat + (n : ℤ) * c i₀

/-- Placewise scalar matrices `t i` act in the determinant-twisted model by the scalar
`∏ i, t i ^ hwTwistPlaceDegree e c i`. -/
theorem hwTwist_piScalar (t : I → Sˣ) :
    hwTwist e c (fun i => Matrix.GeneralLinearGroup.scalar (Fin n) (t i)) =
      Matrix.GeneralLinearGroup.scalar (Fin (hwDim e)) (∏ i, t i ^ hwTwistPlaceDegree e c i) := by
  have hscalar (m : ℕ) (u : Sˣ) :
      (Matrix.GeneralLinearGroup.scalar (Fin m) u).val =
        (u : S) • (1 : Matrix (Fin m) (Fin m) S) := by
    rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  let g : I → Matrix.GeneralLinearGroup (Fin n) S :=
    fun i => Matrix.GeneralLinearGroup.scalar (Fin n) (t i)
  have hdet : (∏ i, Matrix.GeneralLinearGroup.det (g i) ^ c i : Sˣ) =
      ∏ i, t i ^ ((n : ℤ) * c i) :=
    Finset.prod_congr rfl fun i _ => by
      rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, zpow_mul, zpow_natCast]
  have hval : (fun i => (g i).val) = fun i => (t i : S) • (1 : Matrix (Fin n) (Fin n) S) :=
    funext fun i => hscalar n (t i)
  have hprod : (∏ i, t i ^ ((n : ℤ) * c i)) * ∏ i, t i ^ (hwPlaceDegree e i).toNat =
      ∏ i, t i ^ hwTwistPlaceDegree e c i := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hwTwistPlaceDegree, zpow_add, zpow_natCast, mul_comm]
  apply Units.ext
  change ((∏ i, Matrix.GeneralLinearGroup.det (g i) ^ c i : Sˣ) : S) •
    hwEval e (fun i => (g i).val) = _
  rw [hdet, hval, hwEval_piScalar, hscalar, smul_smul, ← hprod, Units.val_mul]
  congr 2
  simp only [Units.coe_prod, Units.val_pow_eq_pow_val]

end Evaluation

end Langlands.Representation.GLHighestWeight
