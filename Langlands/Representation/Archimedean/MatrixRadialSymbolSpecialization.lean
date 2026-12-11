import Langlands.Representation.Archimedean.MatrixRadialPolynomialSymbol
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-! # Specializing the normalized radial symbol to differential operators -/

noncomputable section

open Finset MvPolynomial

namespace Langlands.Archimedean

variable {k R V : Type*} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V] {n : ℕ}

local notation "YPoly" => MvPolynomial (Fin n) k
local notation "XYPoly" => MvPolynomial (Fin n) (MvPolynomial (Fin n) k)
local notation "Δ" => (matrixRadialRootProduct n : XYPoly)

section SpectralEvaluation

variable (P : Fin n → Module.End k V) (hc : ∀ i j, Commute (P i) (P j))

/-- Polynomial evaluation in a commuting family of operators. -/
def matrixRadialSpectralEvaluation : YPoly →ₐ[k] Module.End k V := by
  let S := Algebra.adjoin k (Set.range P)
  have h (x y : S) : Commute x.1 y.1 := by
    have h₁ (i : Fin n) : Commute (P i) y.1 :=
      Algebra.commute_of_mem_adjoin_of_forall_mem_commute y.2 (by
        rintro _ ⟨j, rfl⟩
        exact hc i j)
    exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute x.2 (by
      rintro _ ⟨i, rfl⟩
      exact (h₁ i).symm)).symm
  letI : CommRing S :=
    { (inferInstance : Ring S) with
      mul_comm := fun x y => Subtype.ext (h x y).eq }
  exact S.val.comp (aeval fun i => ⟨P i, Algebra.subset_adjoin (Set.mem_range_self i)⟩)

@[simp] theorem matrixRadialSpectralEvaluation_X (i : Fin n) :
    matrixRadialSpectralEvaluation P hc (X i) = P i := by
  simp [matrixRadialSpectralEvaluation]

end SpectralEvaluation

section OrderedEvaluation

variable (a : Fin n → R) (E : MvPolynomial (Fin n) k →ₐ[k] Module.End k V)

private abbrev cartanEval : YPoly →+* R := eval₂Hom (algebraMap k R) a

private def cartanMonomial (d : Fin n →₀ ℕ) : R := eval a (monomial d 1)

private abbrev scalarAction : R →ₐ[k] Module.End k V := Algebra.lsmul k k V

/-- Evaluate each Cartan monomial as a multiplication operator acting on the
result of evaluating its spectral coefficient. -/
private def orderedEval : XYPoly →+ Module.End k V :=
  (Finsupp.liftAddHom fun d =>
    (AddMonoidHom.mulLeft (scalarAction (cartanMonomial a d))).comp
      E.toRingHom.toAddMonoidHom).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

private theorem orderedEval_monomial (d : Fin n →₀ ℕ) (c : YPoly) :
    orderedEval a E (monomial d c) = scalarAction (cartanMonomial a d) * E c := by
  simp only [orderedEval, AddMonoidHom.comp_apply]
  rw [show AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom (monomial d c) =
      Finsupp.single d c from rfl,
    Finsupp.liftAddHom_apply_single]
  rfl

private theorem orderedEval_C (c : YPoly) : orderedEval a E (C c) = E c := by
  rw [show C c = monomial 0 c from rfl, orderedEval_monomial]
  simp [cartanMonomial, monomial_zero', map_one]

private theorem orderedEval_X_mul (i : Fin n) (p : XYPoly) :
    orderedEval a E (X i * p) = scalarAction (a i) * orderedEval a E p := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [mul_add, map_add, hp, hq]
  | monomial d c =>
    change orderedEval a E (monomial (Finsupp.single i 1) 1 * monomial d c) = _
    rw [monomial_mul_monomial, one_mul, orderedEval_monomial, orderedEval_monomial,
      ← mul_assoc, ← map_mul]
    congr 2
    have h : X i * monomial d (1 : R) = monomial (Finsupp.single i 1 + d) 1 := by
      change monomial (Finsupp.single i 1) 1 * monomial d 1 = _
      rw [monomial_mul_monomial, one_mul]
    rw [cartanMonomial, ← h, map_mul, eval_X]
    rfl

private theorem orderedEval_C_mul (y : YPoly) (p : XYPoly) :
    orderedEval a E (C y * p) = orderedEval a E p * E y := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [mul_add, add_mul, map_add, hp, hq]
  | monomial d c =>
    rw [C_mul_monomial, orderedEval_monomial, orderedEval_monomial,
      mul_comm y c, map_mul, mul_assoc]

private theorem orderedEval_pureCartan_mul (p : YPoly) (q : XYPoly) :
    orderedEval a E (map C p * q) = scalarAction (cartanEval a p) * orderedEval a E q := by
  induction p using MvPolynomial.induction_on generalizing q with
  | C c =>
    rw [map_C, orderedEval_C_mul, eval₂Hom_C]
    change orderedEval a E q * E (algebraMap k YPoly c) =
      scalarAction (algebraMap k R c) * orderedEval a E q
    rw [E.commutes, (scalarAction (k := k) (V := V)).commutes]
    exact (Algebra.commutes c (orderedEval a E q)).symm
  | add p t hp ht => simp only [map_add, add_mul, hp, ht]
  | mul_X p i hp =>
    rw [map_mul (map (C : k →+* YPoly)), map_X, mul_assoc, hp, orderedEval_X_mul,
      map_mul (cartanEval a), eval₂Hom_X', map_mul, mul_assoc]

private theorem euler_map_C (i : Fin n) (p : YPoly) :
    mvPolynomialEuler i (map (C : k →+* YPoly) p) = map C (mvPolynomialEuler i p) := by
  ext e
  simp only [mvPolynomialEuler_coeff, coeff_map, map_mul, map_natCast]

variable (D : Fin n → Derivation k R R) (P : Fin n → Module.End k V)
variable (hD : ∀ i j, D i (a j) = if j = i then a j else 0)
variable (hP : ∀ i x v, P i (x • v) = D i x • v + x • P i v)
variable (hE : ∀ i, E (X i) = P i)

include hD in
private theorem derivation_cartanEval (i : Fin n) (p : YPoly) :
    D i (cartanEval a p) = cartanEval a (mvPolynomialEuler i p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [Derivation.map_algebraMap]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, eval₂Hom_X', Derivation.leibniz, hD, hp, smul_eq_mul,
      mvPolynomialEuler_X, map_add]
    split_ifs <;> simp

include hD hP hE in
private theorem orderedEval_product_rule (i : Fin n) (p : XYPoly) (v : V) :
    P i (orderedEval a E p v) =
      orderedEval a E (mvPolynomialEuler i p + C (X i) * p) v := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [show C c = algebraMap YPoly XYPoly c from rfl, Derivation.map_algebraMap, zero_add]
    rw [show algebraMap YPoly XYPoly c = C c from rfl, orderedEval_C, ← map_mul,
      orderedEval_C, map_mul, hE, Module.End.mul_apply]
  | add p q hp hq =>
    simp only [map_add, mul_add, LinearMap.add_apply, hp, hq]
    abel
  | mul_X p j hp =>
    have hx (q : XYPoly) : orderedEval a E (q * X j) v = a j • orderedEval a E q v := by
      rw [mul_comm, orderedEval_X_mul, Module.End.mul_apply, Algebra.lsmul_apply]
    rw [hx, hP, hp, Derivation.leibniz, hD, mvPolynomialEuler_X, smul_eq_mul, smul_eq_mul]
    rw [show C (X i) * (p * X j) = (C (X i) * p) * X j from (mul_assoc _ _ _).symm]
    simp only [map_add, LinearMap.add_apply]
    rw [mul_comm (X j), hx, hx, smul_add]
    split_ifs <;>
      simp only [mul_zero, map_zero, LinearMap.zero_apply, zero_smul, hx] <;> abel

end OrderedEvaluation

section Specialization

variable (a : Fin n → R) (D : Fin n → Derivation k R R) (P : Fin n → Module.End k V)
variable (b : Fin n → Fin n → R) (hc : ∀ i j, Commute (P i) (P j))

/-- The recursion on the normalized diagonal evaluations for the root coefficients `b`. -/
def matrixRadialDifferentialSequence (f : V) : ℕ → Fin n → V
  | 0, _ => f
  | r + 1, i => P i (matrixRadialDifferentialSequence f r i) -
      ∑ j, b i j • matrixRadialDifferentialSequence f r j

/-- With the Euler product rules on Cartan variables and invertible root differences,
the scalar recursion is evaluation of the polynomial symbol in the commuting operators. -/
def MatrixRadialSymbolSpecializationStatement
    {k R V : Type*} [Field k] [CommRing R] [Algebra k R] [AddCommGroup V] [Module k V] [Module R V]
    [IsScalarTower k R V] {n : ℕ} (a : Fin n → R) (D : Fin n → Derivation k R R)
    (P : Fin n → Module.End k V) (b : Fin n → Fin n → R) (hc : ∀ i j, Commute (P i) (P j))
    [CharZero k] : Prop :=
  (∀ i j, IsUnit (a i - a j) ∨ i = j) →
    (∀ i j, b i j * (a i - a j) = if i = j then 0 else a i) →
    (∀ i, b i i = 0) →
    (∀ i j, D i (a j) = if j = i then a j else 0) →
    (∀ i x v, P i (x • v) = D i x • v + x • P i v) →
    ∀ r f, (∑ i, matrixRadialDifferentialSequence P b f r i) =
      matrixRadialSpectralEvaluation P hc (matrixRadialPolynomialSymbol (n := n) k r) f

private theorem rootProduct_isUnit (ha : ∀ i j, IsUnit (a i - a j) ∨ i = j) :
    IsUnit (cartanEval (k := k) a (matrixRadialRootProduct n)) := by
  simp only [matrixRadialRootProduct, map_prod, map_sub, cartanEval, eval₂Hom_X']
  apply IsUnit.prod_iff.mpr
  intro p hp
  exact (ha p.1 p.2).resolve_right (mem_filter.mp hp).2

private theorem cartanEval_root (ha : ∀ i j, IsUnit (a i - a j) ∨ i = j)
    (hb : ∀ i j, b i j * (a i - a j) = if i = j then 0 else a i)
    (hb₀ : ∀ i, b i i = 0) (i j : Fin n) :
    cartanEval (k := k) a (X i * matrixRadialRootCofactor i j) =
      cartanEval (k := k) a (matrixRadialRootProduct n) * b i j := by
  by_cases hij : i = j
  · subst j
    simp [matrixRadialRootCofactor, hb₀]
  have h := congrArg (cartanEval (k := k) a) (matrixRadialRootCofactor_mul (R := k) hij)
  simp only [map_mul, map_sub, cartanEval, eval₂Hom_X'] at h
  have hu := (ha i j).resolve_right hij
  apply hu.smul_left_cancel.mp
  let c := cartanEval (k := k) a (matrixRadialRootCofactor i j)
  let d := cartanEval (k := k) a (matrixRadialRootProduct n)
  change (a i - a j) * c = d at h
  rw [map_mul, eval₂Hom_X']
  change (a i - a j) * (a i * c) = (a i - a j) * (d * b i j)
  calc
    _ = (a i - a j) * ((b i j * (a i - a j)) * c) := by rw [hb, ite_eq_right hij]
    _ = _ := by rw [← h]; ring

private theorem map_rootCofactor (i j : Fin n) :
    map (C : k →+* YPoly) (matrixRadialRootCofactor i j) = matrixRadialRootCofactor i j := by
  by_cases h : i = j <;> simp only [matrixRadialRootCofactor, h, ite_true, ite_false, map_zero,
    map_prod, map_sub, map_X]

omit [IsScalarTower k R V] in
private theorem scalar_weighted_pow (hP : ∀ i x v, P i (x • v) = D i x • v + x • P i v)
    (i : Fin n) (d : R) (v : V) (r : ℕ) :
    d • P i (d ^ r • v) =
      ((r : R) * D i d) • (d ^ r • v) + d ^ (r + 1) • P i v := by
  cases r with
  | zero => simp
  | succ r =>
    rw [hP, Derivation.leibniz_pow]
    simp only [smul_add, smul_eq_mul, nsmul_eq_mul, Nat.succ_sub_one, ← mul_smul,
      Nat.cast_succ, pow_succ]
    congr 2 <;> ring

set_option maxHeartbeats 600000 in
theorem matrixRadialSymbolSpecialization [CharZero k] :
    MatrixRadialSymbolSpecializationStatement a D P b hc := by
  intro ha hb hb₀ hD hP r f
  let E := matrixRadialSpectralEvaluation P hc
  let H := orderedEval a E
  let δ : YPoly := matrixRadialRootProduct n
  let d := cartanEval a δ
  let w := matrixRadialDifferentialSequence P b f
  have hE (i : Fin n) : E (X i) = P i := matrixRadialSpectralEvaluation_X P hc i
  have hDΔ : map (C : k →+* YPoly) δ = Δ := map_matrixRadialRootProduct C
  have hpure (p : YPoly) (q : XYPoly) :
      H (map C p * q) f = cartanEval a p • H q f :=
    congrArg (fun T : Module.End k V => T f) (orderedEval_pureCartan_mul a E p q)
  have hpow (s : ℕ) (q : XYPoly) : H (Δ ^ s * q) f = d ^ s • H q f := by
    rw [← hDΔ, ← map_pow, hpure, map_pow]
  have hroot (i j : Fin n) (q : XYPoly) :
      H (X i * matrixRadialRootCofactor i j * q) f = (d * b i j) • H q f := by
    have hX : map (C : k →+* YPoly) (X i * matrixRadialRootCofactor i j) =
        X i * matrixRadialRootCofactor i j := by
      simp only [map_mul, map_X, map_rootCofactor]
    rw [← hX, hpure, cartanEval_root a b ha hb hb₀]
  have hderiv (i : Fin n) (q : XYPoly) :
      H (mvPolynomialEuler i Δ * q) f = D i d • H q f := by
    rw [← hDΔ, euler_map_C, hpure, ← derivation_cartanEval a D hD]
  have hrec (s : ℕ) (i : Fin n) : H (matrixRadialNumerator k s i) f = d ^ s • w s i := by
    induction s generalizing i with
    | zero =>
      change orderedEval a E (C 1) f = d ^ 0 • f
      rw [orderedEval_C, map_one, Module.End.one_apply, pow_zero, one_smul]
    | succ s ih =>
      have hΔ (q : XYPoly) : H (Δ * q) f = d • H q f := by rw [← hDΔ, hpure]
      have hshift (q : XYPoly) : H (mvPolynomialEuler i q + C (X i) * q) f =
          P i (H q f) :=
        (orderedEval_product_rule a E D P hD hP hE i q f).symm
      have hcast (q : XYPoly) : H ((s : XYPoly) * q) f = (s : R) • H q f := by
        rw [← map_natCast (map (C : k →+* YPoly)), hpure, map_natCast]
      rw [matrixRadialNumerator]
      simp only [map_sub, map_sum, LinearMap.sub_apply, LinearMap.sum_apply]
      rw [hΔ, hshift, mul_assoc, hcast, hderiv, ih, scalar_weighted_pow D P hP]
      conv_rhs => change d ^ (s + 1) • (P i (w s i) - ∑ j, b i j • w s j)
      simp only [smul_sub, smul_sum, ← mul_smul, mul_assoc, add_sub_cancel_left]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_assoc, hroot, ih, ← mul_smul]
      congr 1
      rw [pow_succ]
      ring
  have heq := congrArg (fun p : XYPoly => H p f) (matrixRadialPolynomialSymbol_identity k r)
  simp only [map_sum, LinearMap.sum_apply, hrec, ← smul_sum, hpow] at heq
  apply ((rootProduct_isUnit (k := k) a ha).pow r).smul_left_cancel.mp
  simpa only [H, orderedEval_C, E, w] using heq

end Specialization

end Langlands.Archimedean
