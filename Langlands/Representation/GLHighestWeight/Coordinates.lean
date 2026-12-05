import Langlands.Representation.GLHighestWeight.GroupStable
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The highest weight representation in coordinates

In the basis `basisPoly e` of the Lie span, right translation by a family `g` of matrices over a
commutative `ℚ`-algebra `S` acts by the matrix `hwEval e g`, obtained by evaluating a fixed
matrix `hwMatrix e` of polynomials in the matrix entries (`subst_basisPolyS`). It is
multiplicative and natural in `S`; to first order it is `1 + ε hwLie e Z` (`hwEval_one_add_smul`);
the coordinate vector `hwVector e` of `hwPoly e` is a highest weight vector
(`hwEval_mulVec_hwVector`), and the scalar matrices act through the total degree
(`hwEval_smul_one`).
-/

noncomputable section

open MvPolynomial
open scoped Matrix

set_option autoImplicit false

namespace Langlands.Representation.GLHighestWeight

variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (e : I → Fin n → ℕ)

theorem map_smul_eq {R T σ : Type*} [CommRing R] [CommRing T] (φ : R →+* T) (c : R)
    (p : MvPolynomial σ R) : map φ (c • p) = φ c • map φ p := by
  rw [MvPolynomial.smul_eq_C_mul, map_mul, map_C, ← MvPolynomial.smul_eq_C_mul]

section Naturality

variable {S T : Type*} [CommRing S] [Algebra ℚ S] [CommRing T] [Algebra ℚ T]

theorem map_basisPolyS (φ : S →+* T) (j : Fin (hwDim e)) :
    map φ (basisPolyS e S j) = basisPolyS e T j := by
  simp only [basisPolyS, MvPolynomial.map_map]
  rw [show φ.comp (algebraMap ℚ S) = algebraMap ℚ T from RingHom.ext_rat _ _]

theorem coord_map (φ : S →+* T) (q : MvPolynomial (Var I n) S) :
    coord e T (map φ q) = fun j => φ (coord e S q j) := by
  funext j
  simp only [coord, Matrix.vecMul, dotProduct, map_sum, map_mul, Matrix.map_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← map_basisPolyS e φ k, fischer_map]
  congr 1
  rw [← RingHom.comp_apply φ (algebraMap ℚ S),
    RingHom.ext_rat (φ.comp (algebraMap ℚ S)) (algebraMap ℚ T)]

theorem basisPolyS_rat (j : Fin (hwDim e)) : basisPolyS e ℚ j = basisPoly e j := by
  rw [basisPolyS, Algebra.algebraMap_self, map_id]

theorem eq_sum_coord {q : MvPolynomial (Var I n) ℚ} (hq : q ∈ lieSpan ℚ e) :
    q = ∑ j, coord e ℚ q j • basisPolyS e ℚ j := by
  rw [← span_basisPoly, Submodule.mem_span_range_iff_exists_fun] at hq
  obtain ⟨c, rfl⟩ := hq
  have h : basisPoly e = basisPolyS e ℚ := funext fun j => (basisPolyS_rat e j).symm
  rw [h, coord_sum]

theorem eq_of_sum_eq (c c' : Fin (hwDim e) → S)
    (h : ∑ j, c j • basisPolyS e S j = ∑ j, c' j • basisPolyS e S j) : c = c' := by
  rw [← coord_sum e S c, h, coord_sum]

end Naturality

section Universal

/-- The universal family of matrices: the entries are the variables. -/
def univMatrix : I → Matrix (Fin n) (Fin n) (MvPolynomial (Var I n) ℚ) :=
  fun i a c => X (i, a, c)

/-- The matrix of polynomials in the matrix entries giving right translation on the basis of
the Lie span. -/
def hwMatrix : Matrix (Fin (hwDim e)) (Fin (hwDim e)) (MvPolynomial (Var I n) ℚ) :=
  Matrix.of fun j l => coord e _ (subst univMatrix (basisPolyS e (MvPolynomial (Var I n) ℚ) l)) j

theorem subst_univMatrix_basisPolyS (l : Fin (hwDim e)) :
    subst univMatrix (basisPolyS e (MvPolynomial (Var I n) ℚ) l) =
      ∑ j, hwMatrix e j l • basisPolyS e (MvPolynomial (Var I n) ℚ) j := by
  refine MvPolynomial.ext _ _ fun β => ?_
  apply MvPolynomial.funext
  intro g
  let ψ : MvPolynomial (Var I n) ℚ →+* ℚ := MvPolynomial.eval g
  let gM : I → Matrix (Fin n) (Fin n) ℚ := fun i a c => g (i, a, c)
  have h1 : ∀ P : MvPolynomial (Var I n) (MvPolynomial (Var I n) ℚ),
      eval g (P.coeff β) = (map ψ P).coeff β := fun P => (coeff_map ψ P β).symm
  rw [h1, h1]
  suffices H : map ψ (subst univMatrix (basisPolyS e (MvPolynomial (Var I n) ℚ) l)) =
      map ψ (∑ j, hwMatrix e j l • basisPolyS e (MvPolynomial (Var I n) ℚ) j) by rw [H]
  have hY : (fun i => (univMatrix (I := I) (n := n) i).map ψ) = gM := by
    funext i a c
    simp [univMatrix, ψ, gM]
  rw [map_subst, map_basisPolyS, map_sum, hY]
  simp only [map_smul_eq, map_basisPolyS]
  have hc : ∀ j, ψ (hwMatrix e j l) = coord e ℚ (subst gM (basisPolyS e ℚ l)) j := by
    intro j
    simp only [hwMatrix, Matrix.of_apply]
    rw [← hY, ← map_basisPolyS e ψ l, ← map_subst, coord_map]
  simp only [hc]
  refine eq_sum_coord e (subst_mem_lieSpan e gM ?_)
  rw [basisPolyS_rat]
  exact basisPoly_mem e l

end Universal

section Evaluation

variable {S : Type*} [CommRing S] [Algebra ℚ S]

/-- Evaluation of polynomials in the matrix entries at the family `g`. -/
def evalAt (g : I → Matrix (Fin n) (Fin n) S) : MvPolynomial (Var I n) ℚ →ₐ[ℚ] S :=
  aeval fun v => g v.1 v.2.1 v.2.2

/-- The matrix by which right translation by `g` acts on the basis of the Lie span. -/
def hwEval (g : I → Matrix (Fin n) (Fin n) S) : Matrix (Fin (hwDim e)) (Fin (hwDim e)) S :=
  (hwMatrix e).map (evalAt g)

theorem subst_basisPolyS (g : I → Matrix (Fin n) (Fin n) S) (l : Fin (hwDim e)) :
    subst g (basisPolyS e S l) = ∑ j, hwEval e g j l • basisPolyS e S j := by
  have h := congrArg (map (evalAt g).toRingHom) (subst_univMatrix_basisPolyS e l)
  have hY : (fun i => (univMatrix (I := I) (n := n) i).map (evalAt g).toRingHom) = g := by
    funext i a c
    simp [univMatrix, evalAt]
  rw [map_subst, map_basisPolyS, map_sum, hY] at h
  rw [h]
  simp only [map_smul_eq, map_basisPolyS]
  rfl

theorem subst_sum_basisPolyS (g : I → Matrix (Fin n) (Fin n) S) (w : Fin (hwDim e) → S) :
    subst g (∑ l, w l • basisPolyS e S l) =
      ∑ j, (hwEval e g *ᵥ w) j • basisPolyS e S j := by
  simp only [map_sum, map_smul, subst_basisPolyS, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

theorem hwEval_mul (g h : I → Matrix (Fin n) (Fin n) S) :
    hwEval e (g * h) = hwEval e g * hwEval e h := by
  ext j l
  have key := subst_mul_apply g h (basisPolyS e S l)
  rw [subst_basisPolyS, subst_basisPolyS, map_sum] at key
  simp only [map_smul, subst_basisPolyS, Finset.smul_sum, smul_smul] at key
  rw [Finset.sum_comm] at key
  simp only [← Finset.sum_smul] at key
  have := congrFun (eq_of_sum_eq e _ _ key) j
  rw [this, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem hwEval_one : hwEval e (1 : I → Matrix (Fin n) (Fin n) S) = 1 := by
  ext j l
  have key := subst_basisPolyS e (1 : I → Matrix (Fin n) (Fin n) S) l
  rw [subst_one, AlgHom.id_apply] at key
  have h1 : basisPolyS e S l = ∑ j, (1 : Matrix (Fin (hwDim e)) (Fin (hwDim e)) S) j l •
      basisPolyS e S j := by
    simp [Matrix.one_apply]
  rw [h1] at key
  exact (congrFun (eq_of_sum_eq e _ _ key) j).symm

theorem hwEval_map {T : Type*} [CommRing T] [Algebra ℚ T] (φ : S →+* T)
    (g : I → Matrix (Fin n) (Fin n) S) :
    hwEval e (fun i => (g i).map φ) = (hwEval e g).map φ := by
  ext j l
  have key := congrArg (map φ) (subst_basisPolyS e g l)
  rw [map_subst, map_basisPolyS, subst_basisPolyS, map_sum] at key
  simp only [map_smul_eq, map_basisPolyS] at key
  exact congrFun (eq_of_sum_eq e _ _ key) j

/-! ### The Lie algebra -/

/-- The rational matrix of `D_{E^{(i)}_{ab}}` on the basis of the Lie span. -/
def hwLieQ (v : Var I n) : Matrix (Fin (hwDim e)) (Fin (hwDim e)) ℚ :=
  Matrix.of fun j l => coord e ℚ (der (unit v.1 v.2.1 v.2.2) (basisPolyS e ℚ l)) j

/-- The matrix of `D_Z` on the basis of the Lie span. -/
def hwLie (Z : I → Matrix (Fin n) (Fin n) S) : Matrix (Fin (hwDim e)) (Fin (hwDim e)) S :=
  ∑ v : Var I n, Z v.1 v.2.1 v.2.2 • (hwLieQ e v).map (algebraMap ℚ S)

omit [Fintype I] in
theorem map_unit_eq {R T : Type*} [CommRing R] [CommRing T] (φ : R →+* T) (i : I) (a b : Fin n) :
    (fun j => ((unit i a b : I → Matrix (Fin n) (Fin n) R) j).map φ) = unit i a b := by
  funext j r c
  by_cases hj : j = i
  · subst hj
    simp only [unit, Pi.single_eq_same, Matrix.map_apply, Matrix.single_apply]
    split_ifs <;> simp
  · simp [unit, hj]

theorem der_basisPolyS (Z : I → Matrix (Fin n) (Fin n) S) (l : Fin (hwDim e)) :
    der Z (basisPolyS e S l) = ∑ j, hwLie e Z j l • basisPolyS e S j := by
  have hv : ∀ v : Var I n, der (unit v.1 v.2.1 v.2.2) (basisPolyS e S l) =
      ∑ j, algebraMap ℚ S (hwLieQ e v j l) • basisPolyS e S j := by
    intro v
    have hmem : der (unit v.1 v.2.1 v.2.2) (basisPolyS e ℚ l) ∈ lieSpan ℚ e := by
      rw [basisPolyS_rat]
      exact isDerStable_lieSpan ℚ e _ _ (basisPoly_mem e l)
    have h := congrArg (map (algebraMap ℚ S)) (eq_sum_coord e hmem)
    rw [map_der, map_unit_eq, map_sum] at h
    simp only [map_smul_eq, map_basisPolyS] at h
    simpa only [hwLieQ, Matrix.of_apply] using h
  rw [der_eq_sum_unit, derivation_sum_apply]
  simp only [Derivation.smul_apply, hv, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  simp [hwLie, Matrix.sum_apply]

theorem hwEval_one_add_smul (ε : S) (hε : ε * ε = 0) (Z : I → Matrix (Fin n) (Fin n) S) :
    hwEval e (1 + ε • Z) = 1 + ε • hwLie e Z := by
  ext j l
  have key := subst_basisPolyS e (1 + ε • Z) l
  rw [subst_one_add_smul ε hε, der_basisPolyS, Finset.smul_sum] at key
  have h1 : basisPolyS e S l + ∑ j, ε • hwLie e Z j l • basisPolyS e S j =
      ∑ j, (1 + ε • hwLie e Z) j l • basisPolyS e S j := by
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, add_smul,
      Finset.sum_add_distrib, smul_eq_mul, mul_smul]
    simp
  rw [h1] at key
  exact (congrFun (eq_of_sum_eq e _ _ key) j).symm

/-! ### The highest weight vector -/

/-- The coordinates of `hwPoly e` in the basis of the Lie span. -/
def hwVector : Fin (hwDim e) → ℚ := coord e ℚ (hwPoly ℚ e)

theorem hwPoly_eq_sum :
    hwPoly S e = ∑ j, algebraMap ℚ S (hwVector e j) • basisPolyS e S j := by
  have h := congrArg (map (algebraMap ℚ S)) (eq_sum_coord e (hwPoly_mem_lieSpan ℚ e))
  rw [map_hwPoly, map_sum] at h
  simp only [map_smul_eq, map_basisPolyS] at h
  exact h

/-- **Highest weight.** An upper triangular family `u` multiplies the highest weight vector by
`∏_i ∏_c u_i(c, c)^{λ_{i,c}}`. -/
theorem hwEval_mulVec_hwVector (u : I → Matrix (Fin n) (Fin n) S)
    (hu : ∀ i, (u i).BlockTriangular id) :
    hwEval e u *ᵥ (fun j => algebraMap ℚ S (hwVector e j)) =
      (∏ i, ∏ c, u i c c ^ hwWeight e i c) • fun j => algebraMap ℚ S (hwVector e j) := by
  apply eq_of_sum_eq e
  rw [← subst_sum_basisPolyS, ← hwPoly_eq_sum, subst_hwPoly u hu, hwPoly_eq_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [smul_smul]
  rfl

omit [DecidableEq I] in
theorem eval_hwPoly_one :
    eval (fun v : Var I n => if v.2.1 = v.2.2 then (1 : ℚ) else 0) (hwPoly ℚ e) = 1 := by
  simp only [hwPoly, map_prod, map_pow]
  refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun m _ => ?_
  rw [minor, RingHom.map_det]
  have : (eval (fun v : Var I n => if v.2.1 = v.2.2 then (1 : ℚ) else 0)).mapMatrix
      (minorMatrix ℚ i (m + 1) m.isLt) = 1 := by
    ext r c
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, minorMatrix, Matrix.of_apply, eval_X,
      Matrix.one_apply, Fin.castLE_inj]
  rw [this, Matrix.det_one, one_pow]

theorem hwVector_ne_zero : hwVector e ≠ 0 := by
  intro h
  have h0 : hwPoly ℚ e = 0 := by
    rw [hwPoly_eq_sum (S := ℚ)]
    simp [h]
  have := eval_hwPoly_one e
  rw [h0, map_zero] at this
  exact zero_ne_one this

theorem hwDim_pos : 0 < hwDim e := by
  by_contra h
  apply hwVector_ne_zero e
  funext j
  exact absurd j.isLt (by omega)

/-! ### Scalar matrices -/

omit [DecidableEq I] [Algebra ℚ S] in
theorem subst_smul_one_monomial (t : S) (d : Var I n →₀ ℕ) (r : S) :
    subst (fun _ => t • (1 : Matrix (Fin n) (Fin n) S)) (monomial d r) =
      t ^ d.degree • monomial d r := by
  induction d using Finsupp.induction generalizing r with
  | zero => simp
  | single_add v k d _ _ ih =>
    obtain ⟨i, a, c⟩ := v
    rw [monomial_single_add, map_mul, map_pow, ih, subst_X, map_add, Finsupp.degree_single]
    rw [Finset.sum_eq_single c]
    · simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        MvPolynomial.smul_eq_C_mul]
      rw [pow_add, mul_pow, ← C_pow, C_mul]
      ring
    · intro a' _ ha'
      simp [ha']
    · simp

omit [DecidableEq I] [Algebra ℚ S] in
theorem subst_smul_one_of_isWeightedHomogeneous (t : S) {q : MvPolynomial (Var I n) S} {D : ℤ}
    (hq : IsWeightedHomogeneous (colWeight (fun (_ : I) (_ : Fin n) => (1 : ℤ))) q D) :
    subst (fun _ => t • (1 : Matrix (Fin n) (Fin n) S)) q = t ^ D.toNat • q := by
  rw [q.as_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [subst_smul_one_monomial]
  congr 2
  have h := hq (mem_support_iff.mp hd)
  have hdeg : ((d.degree : ℕ) : ℤ) = ∑ a ∈ d.support, ((d a : ℕ) : ℤ) := by
    rw [← Nat.cast_sum]
    rfl
  have : (Finsupp.weight (colWeight (fun (_ : I) (_ : Fin n) => (1 : ℤ)))) d =
      ((d.degree : ℕ) : ℤ) := by
    simp [Finsupp.weight_apply, colWeight, Finsupp.sum, hdeg]
  omega

/-- The scalar matrix `t` acts by `t ^ D`, `D` the total degree of `hwPoly e`. -/
theorem hwEval_smul_one (t : S) :
    hwEval e (fun _ => t • (1 : Matrix (Fin n) (Fin n) S)) = t ^ (hwDegree e).toNat • 1 := by
  ext j l
  have key := subst_basisPolyS e (fun _ => t • (1 : Matrix (Fin n) (Fin n) S)) l
  have hhom : IsWeightedHomogeneous (colWeight (fun (_ : I) (_ : Fin n) => (1 : ℤ)))
      (basisPolyS e S l) (hwDegree e) := by
    have h := isWeightedHomogeneous_of_mem_lieSpan ℚ e (basisPoly_mem e l)
    intro d hd
    rw [basisPolyS, coeff_map] at hd
    exact h (fun h0 => hd (by rw [h0, map_zero]))
  rw [subst_smul_one_of_isWeightedHomogeneous t hhom] at key
  have h1 : t ^ (hwDegree e).toNat • basisPolyS e S l =
      ∑ j, (t ^ (hwDegree e).toNat • (1 : Matrix (Fin (hwDim e)) (Fin (hwDim e)) S)) j l •
        basisPolyS e S j := by
    simp [Matrix.one_apply, Matrix.smul_apply]
  rw [h1] at key
  exact (congrFun (eq_of_sum_eq e _ _ key) j).symm

end Evaluation

end Langlands.Representation.GLHighestWeight
