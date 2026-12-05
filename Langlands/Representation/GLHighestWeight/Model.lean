import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.DualNumber
import Mathlib.Tactic.LinearCombination

/-!
# The polynomial model of `∏_{i ∈ I} GL_n`

Polynomials in the entries `x_{i,r,c}` of a family of `n × n` matrices indexed by `I`, with the
right translation action `p(x) ↦ p(x g)` of `∏_i GL_n` (`subst`), its infinitesimal version
`D_Z` (`der`), and the products of leading principal minors `∏_i ∏_m Δ^{(i)}_{m+1}^{e_{i,m}}`
(`hwPoly`), which are highest weight vectors for the upper triangular matrices.
-/

noncomputable section

open MvPolynomial

set_option autoImplicit false

namespace Langlands.Representation.GLHighestWeight

/-- The variables: `(i, r, c)` is the entry `(r, c)` of the `i`-th matrix. -/
abbrev Var (I : Type*) (n : ℕ) := I × Fin n × Fin n

variable {I : Type*} {n : ℕ}

section Derivation

variable {k : Type*} [CommRing k]

/-- The derivation `D_Z` of right translation by `1 + εZ`:
`D_Z(x_{i,r,c}) = Σ_a x_{i,r,a} Z_i(a, c)`. -/
def der (Z : I → Matrix (Fin n) (Fin n) k) :
    Derivation k (MvPolynomial (Var I n) k) (MvPolynomial (Var I n) k) :=
  mkDerivation k fun v => ∑ a, Z v.1 a v.2.2 • (X (v.1, v.2.1, a) : MvPolynomial (Var I n) k)

theorem der_X (Z : I → Matrix (Fin n) (Fin n) k) (i : I) (r c : Fin n) :
    der Z (X (i, r, c)) = ∑ a, Z i a c • (X (i, r, a) : MvPolynomial (Var I n) k) :=
  mkDerivation_X _ _ _

theorem derivation_sum_apply {ι : Type*} (s : Finset ι)
    (f : ι → Derivation k (MvPolynomial (Var I n) k) (MvPolynomial (Var I n) k))
    (p : MvPolynomial (Var I n) k) : (∑ i ∈ s, f i) p = ∑ i ∈ s, f i p := by
  have := map_sum (Derivation.coeFnAddMonoidHom (R := k) (A := MvPolynomial (Var I n) k)
    (M := MvPolynomial (Var I n) k)) f s
  simp only [Derivation.coeFnAddMonoidHom_apply] at this
  rw [this, Finset.sum_apply]

variable [Fintype I] [DecidableEq I]

/-- `D_Z = Σ_{i,r,a,c} Z_i(a,c) x_{i,r,a} ∂/∂x_{i,r,c}`. -/
theorem der_eq_sum (Z : I → Matrix (Fin n) (Fin n) k) :
    der Z = ∑ v : Var I n, ∑ a, Z v.1 a v.2.2 •
      (X (v.1, v.2.1, a) : MvPolynomial (Var I n) k) • pderiv v := by
  classical
  apply derivation_ext
  intro w
  rw [der_X]
  simp only [derivation_sum_apply, Derivation.smul_apply, pderiv_X, Pi.single_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single w]
  · simp
  · intro v _ hv
    simp [hv.symm]
  · simp

theorem der_apply (Z : I → Matrix (Fin n) (Fin n) k) (p : MvPolynomial (Var I n) k) :
    der Z p = ∑ v : Var I n, ∑ a, Z v.1 a v.2.2 •
      ((X (v.1, v.2.1, a) : MvPolynomial (Var I n) k) * pderiv v p) := by
  conv_lhs => rw [der_eq_sum]
  simp [Derivation.smul_apply, smul_eq_mul]

omit [Fintype I] [DecidableEq I] in
theorem der_add (Z W : I → Matrix (Fin n) (Fin n) k) : der (Z + W) = der Z + der W := by
  apply derivation_ext
  rintro ⟨i, r, c⟩
  simp [der_X, add_smul, Finset.sum_add_distrib]

omit [Fintype I] [DecidableEq I] in
theorem der_smul (t : k) (Z : I → Matrix (Fin n) (Fin n) k) : der (t • Z) = t • der Z := by
  apply derivation_ext
  rintro ⟨i, r, c⟩
  simp [der_X, Finset.smul_sum, smul_smul]

omit [Fintype I] [DecidableEq I] in
/-- `Z ↦ D_Z` as a linear map. -/
def derLin : (I → Matrix (Fin n) (Fin n) k) →ₗ[k]
    Derivation k (MvPolynomial (Var I n) k) (MvPolynomial (Var I n) k) where
  toFun := der
  map_add' := der_add
  map_smul' := der_smul

omit [Fintype I] [DecidableEq I] in
@[simp] theorem derLin_apply (Z : I → Matrix (Fin n) (Fin n) k) : derLin Z = der Z := rfl

omit [Fintype I] [DecidableEq I] in
theorem der_zero : der (0 : I → Matrix (Fin n) (Fin n) k) = 0 := map_zero derLin

omit [Fintype I] [DecidableEq I] in
theorem der_sub (Z W : I → Matrix (Fin n) (Fin n) k) : der (Z - W) = der Z - der W :=
  map_sub derLin Z W

omit [Fintype I] [DecidableEq I] in
theorem der_sum {ι : Type*} (s : Finset ι) (Z : ι → I → Matrix (Fin n) (Fin n) k) :
    der (∑ j ∈ s, Z j) = ∑ j ∈ s, der (Z j) :=
  map_sum derLin Z s

omit [Fintype I] [DecidableEq I] in
/-- `Z ↦ D_Z` is a Lie algebra homomorphism: `D_{ZW - WZ} = [D_Z, D_W]`. -/
theorem der_commutator (Z W : I → Matrix (Fin n) (Fin n) k) :
    der (Z * W - W * Z) = ⁅der Z, der W⁆ := by
  apply derivation_ext
  rintro ⟨i, r, c⟩
  simp only [Derivation.commutator_apply, der_X, map_sum, Derivation.map_smul, Pi.sub_apply,
    Pi.mul_apply, Matrix.sub_apply, Matrix.mul_apply, sub_smul, Finset.sum_sub_distrib,
    Finset.smul_sum, smul_smul, Finset.sum_smul]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    ring_nf
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    ring_nf

omit [Fintype I] in
/-- The matrix unit `E^{(i)}_{ab}` of the factor `i`. -/
def unit (i : I) (a b : Fin n) : I → Matrix (Fin n) (Fin n) k :=
  Pi.single i (Matrix.single a b 1)

theorem eq_sum_unit (Z : I → Matrix (Fin n) (Fin n) k) :
    Z = ∑ v : Var I n, Z v.1 v.2.1 v.2.2 • unit v.1 v.2.1 v.2.2 := by
  classical
  funext i a b
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply, unit]
  rw [Fintype.sum_eq_single (i, a, b)]
  · simp
  · rintro ⟨i', a', b'⟩ h
    by_cases hi : i' = i
    · subst hi
      have : ¬ (a' = a ∧ b' = b) := fun hab => h (by rw [hab.1, hab.2])
      simp [this]
    · simp [hi]

theorem der_eq_sum_unit (Z : I → Matrix (Fin n) (Fin n) k) :
    der Z = ∑ v : Var I n, Z v.1 v.2.1 v.2.2 • der (unit v.1 v.2.1 v.2.2) := by
  conv_lhs => rw [eq_sum_unit Z]
  rw [der_sum]
  simp [der_smul]

omit [Fintype I] in
theorem der_unit_X (i : I) (a b : Fin n) (j : I) (r c : Fin n) :
    der (unit i a b) (X (j, r, c) : MvPolynomial (Var I n) k) =
      if j = i ∧ c = b then X (i, r, a) else 0 := by
  classical
  rw [der_X]
  by_cases hj : j = i
  · subst hj
    by_cases hc : c = b
    · subst hc
      rw [Finset.sum_eq_single a]
      · simp [unit]
      · intro a' _ ha'
        simp [unit, Ne.symm ha']
      · simp
    · simp [unit, Ne.symm hc, hc]
  · simp [unit, hj]

omit [Fintype I] [DecidableEq I] in
/-- `D_Z` commutes with change of coefficients. -/
theorem map_der {S : Type*} [CommRing S] (φ : k →+* S) (Z : I → Matrix (Fin n) (Fin n) k)
    (p : MvPolynomial (Var I n) k) :
    map φ (der Z p) = der (fun i => (Z i).map φ) (map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp =>
    obtain ⟨i, r, c⟩ := v
    simp only [Derivation.leibniz, map_add, map_mul, smul_eq_mul, hp, map_X, der_X, map_sum]
    simp [Matrix.map_apply, map_X, MvPolynomial.smul_eq_C_mul]

end Derivation

section Substitution

variable {S : Type*} [CommRing S]

/-- Right translation `p(x) ↦ p(x g)`: the substitution `x_{i,r,c} ↦ Σ_a x_{i,r,a} g_i(a,c)`.
It defines a left action, `subst (g * h) = subst g ∘ subst h`. -/
def subst [Fintype I] (g : I → Matrix (Fin n) (Fin n) S) :
    MvPolynomial (Var I n) S →ₐ[S] MvPolynomial (Var I n) S :=
  aeval fun v => ∑ a, X (v.1, v.2.1, a) * C (g v.1 a v.2.2)

variable [Fintype I]

theorem subst_X (g : I → Matrix (Fin n) (Fin n) S) (i : I) (r c : Fin n) :
    subst g (X (i, r, c)) = ∑ a, X (i, r, a) * C (g i a c) :=
  aeval_X _ _

@[simp] theorem subst_C (g : I → Matrix (Fin n) (Fin n) S) (a : S) :
    subst g (C a) = C a := by
  simp [subst]

theorem subst_mul (g h : I → Matrix (Fin n) (Fin n) S) :
    subst (g * h) = (subst g).comp (subst h) := by
  apply MvPolynomial.algHom_ext
  rintro ⟨i, r, c⟩
  simp only [AlgHom.comp_apply, subst_X, map_sum, map_mul, subst_C, Pi.mul_apply,
    Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem subst_one : subst (1 : I → Matrix (Fin n) (Fin n) S) = AlgHom.id S _ := by
  classical
  apply MvPolynomial.algHom_ext
  rintro ⟨i, r, c⟩
  rw [subst_X, Finset.sum_eq_single c]
  · simp
  · intro a _ ha
    simp [ha]
  · simp

theorem subst_mul_apply (g h : I → Matrix (Fin n) (Fin n) S) (p : MvPolynomial (Var I n) S) :
    subst (g * h) p = subst g (subst h p) := by
  rw [subst_mul, AlgHom.comp_apply]

/-- Right translation commutes with change of coefficients. -/
theorem map_subst {T : Type*} [CommRing T] (φ : S →+* T) (g : I → Matrix (Fin n) (Fin n) S)
    (p : MvPolynomial (Var I n) S) :
    map φ (subst g p) = subst (fun i => (g i).map φ) (map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp =>
    obtain ⟨i, r, c⟩ := v
    simp only [map_mul, hp, map_X, subst_X, map_sum, map_C, Matrix.map_apply]

/-- To first order, right translation by `1 + eZ` with `e² = 0` is `1 + e D_Z`. -/
theorem subst_one_add_smul [DecidableEq I] (e : S) (he : e * e = 0)
    (Z : I → Matrix (Fin n) (Fin n) S) (p : MvPolynomial (Var I n) S) :
    subst (1 + e • Z) p = p + e • der Z p := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, hp, hq, map_add, smul_add]; abel
  | mul_X p v hp =>
    obtain ⟨i, r, c⟩ := v
    have hX : subst (1 + e • Z) (X (i, r, c)) = X (i, r, c) + e • der Z (X (i, r, c)) := by
      rw [subst_X, der_X, Finset.smul_sum]
      simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply, map_add, mul_add, Finset.sum_add_distrib, smul_eq_mul]
      congr 1
      · rw [Finset.sum_eq_single c]
        · simp
        · intro a _ ha
          simp [ha]
        · simp
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [smul_smul, MvPolynomial.smul_eq_C_mul, mul_comm]
    rw [map_mul, hp, hX, Derivation.leibniz]
    have hC : (C e : MvPolynomial (Var I n) S) * C e = 0 := by rw [← C_mul, he, C_0]
    simp only [MvPolynomial.smul_eq_C_mul, smul_eq_mul]
    linear_combination (der Z p * der Z (X (i, r, c))) * hC

end Substitution

section Minors

variable (k : Type*) [CommRing k]

/-- The leading `m × m` block of the `i`-th matrix of variables. -/
def minorMatrix (i : I) (m : ℕ) (hm : m ≤ n) :
    Matrix (Fin m) (Fin m) (MvPolynomial (Var I n) k) :=
  Matrix.of fun r c => X (i, Fin.castLE hm r, Fin.castLE hm c)

/-- The leading principal minor `Δ^{(i)}_m`, the determinant of the leading `m × m` block of the
`i`-th matrix of variables. -/
def minor (i : I) (m : ℕ) (hm : m ≤ n) : MvPolynomial (Var I n) k :=
  (minorMatrix k i m hm).det

/-- The product of leading principal minors `∏_i ∏_{m < n} Δ^{(i)}_{m+1}^{e_{i,m}}`. -/
def hwPoly [Fintype I] (e : I → Fin n → ℕ) : MvPolynomial (Var I n) k :=
  ∏ i, ∏ m : Fin n, minor k i (m + 1) m.isLt ^ e i m

/-- The weight of `hwPoly e`: at the factor `i` and the index `c`, the sum of the exponents
`e_{i,m}` with `c ≤ m`. -/
def hwWeight (e : I → Fin n → ℕ) (i : I) (c : Fin n) : ℕ :=
  ∑ m with c ≤ m, e i m

variable {k}

theorem map_minor {T : Type*} [CommRing T] (φ : k →+* T) (i : I) (m : ℕ) (hm : m ≤ n) :
    map φ (minor k i m hm) = minor T i m hm := by
  rw [minor, minor, RingHom.map_det]
  congr 1
  ext r c
  simp [minorMatrix]

theorem map_hwPoly [Fintype I] {T : Type*} [CommRing T] (φ : k →+* T) (e : I → Fin n → ℕ) :
    map φ (hwPoly k e) = hwPoly T e := by
  simp only [hwPoly, map_prod, map_pow, map_minor]

private theorem sum_castLE_of_zero {M : Type*} [AddCommMonoid M] {m : ℕ} (hm : m ≤ n)
    (F : Fin n → M) (hF : ∀ a : Fin n, m ≤ a.val → F a = 0) :
    ∑ a, F a = ∑ a : Fin m, F (Fin.castLE hm a) := by
  classical
  rw [show (∑ a : Fin m, F (Fin.castLE hm a)) =
      ∑ a : Fin m, F (Fin.castLEEmb hm a) from rfl, ← Finset.sum_map]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro a _ ha
  apply hF
  by_contra h
  push Not at h
  exact ha (Finset.mem_map.mpr ⟨⟨a.val, h⟩, Finset.mem_univ _, by ext; simp⟩)

private theorem prod_castLE {M : Type*} [CommMonoid M] {m : ℕ} (hm : m ≤ n) (F : Fin n → M) :
    ∏ a : Fin m, F (Fin.castLE hm a) = ∏ a with a.val < m, F a := by
  classical
  rw [show (∏ a : Fin m, F (Fin.castLE hm a)) =
      ∏ a : Fin m, F (Fin.castLEEmb hm a) from rfl, ← Finset.prod_map]
  congr 1
  ext a
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨b, rfl⟩
    simp
  · intro h
    exact ⟨⟨a.val, h⟩, by ext; simp⟩

variable {S : Type*} [CommRing S] [Fintype I]

/-- Right translation by an upper triangular `u` multiplies `Δ^{(i)}_m` by
`∏_{c < m} u_i(c, c)`. -/
theorem subst_minor (u : I → Matrix (Fin n) (Fin n) S) (hu : ∀ i, (u i).BlockTriangular id)
    (i : I) (m : ℕ) (hm : m ≤ n) :
    subst u (minor S i m hm) = (∏ c with c.val < m, u i c c) • minor S i m hm := by
  rw [minor, AlgHom.map_det]
  have hmat : (subst u).mapMatrix (minorMatrix S i m hm) =
      minorMatrix S i m hm * Matrix.of fun a c => C (u i (Fin.castLE hm a) (Fin.castLE hm c)) := by
    refine Matrix.ext fun r c => ?_
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, minorMatrix, Matrix.of_apply, subst_X,
      Matrix.mul_apply]
    apply sum_castLE_of_zero hm
    intro a ha
    have : u i a (Fin.castLE hm c) = 0 := hu i (by
      change (Fin.castLE hm c) < a
      rw [Fin.lt_def]
      simp only [Fin.val_castLE]
      omega)
    simp [this]
  rw [hmat, Matrix.det_mul, mul_comm, Matrix.det_of_isUpperTriangular]
  · simp only [Matrix.of_apply]
    rw [← map_prod, ← MvPolynomial.smul_eq_C_mul, prod_castLE hm (fun c => u i c c)]
  · intro a b hab
    simp only [Matrix.of_apply]
    rw [hu i (by
      change Fin.castLE hm b < Fin.castLE hm a
      exact hab), C_0]

/-- Right translation by an upper triangular `u` multiplies `hwPoly e` by
`∏_i ∏_c u_i(c, c)^{λ_{i,c}}`, `λ = hwWeight e`. -/
theorem subst_hwPoly (u : I → Matrix (Fin n) (Fin n) S) (hu : ∀ i, (u i).BlockTriangular id)
    (e : I → Fin n → ℕ) :
    subst u (hwPoly S e) = (∏ i, ∏ c, u i c c ^ hwWeight e i c) • hwPoly S e := by
  classical
  have key (i : I) : ∏ m : Fin n, (∏ c with c.val < m.val + 1, u i c c) ^ e i m =
      ∏ c, u i c c ^ hwWeight e i c := by
    simp only [hwWeight, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow]
    simp only [Finset.prod_filter]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun c _ => Finset.prod_congr rfl fun m _ => ?_
    have h : (c.val < m.val + 1) ↔ c ≤ m := by rw [Fin.le_iff_val_le_val]; omega
    simp only [h]
  simp only [hwPoly, map_prod, map_pow, subst_minor u hu, MvPolynomial.smul_eq_C_mul, mul_pow,
    Finset.prod_mul_distrib]
  congr 1
  simp only [← map_pow, ← map_prod]
  congr 1
  exact Finset.prod_congr rfl fun i _ => key i

private theorem one_add_mul_pow {R : Type*} [CommRing R] (e a : R) (he : e * e = 0) (m : ℕ) :
    (1 + e * a) ^ m = 1 + e * (m * a) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih]
    push_cast
    linear_combination (m * a * a) * he

private theorem prod_one_add_mul {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (e : R)
    (he : e * e = 0) (a : ι → R) : ∏ j ∈ s, (1 + e * a j) = 1 + e * ∑ j ∈ s, a j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, ih]
    linear_combination (a j * ∑ j ∈ s, a j) * he

/-- The derivation `D_Z` of an upper triangular `Z` multiplies `hwPoly e` by
`Σ_i Σ_c λ_{i,c} Z_i(c, c)`, `λ = hwWeight e`. -/
theorem der_hwPoly [DecidableEq I] (Z : I → Matrix (Fin n) (Fin n) k)
    (hZ : ∀ i, (Z i).BlockTriangular id) (e : I → Fin n → ℕ) :
    der Z (hwPoly k e) = (∑ i, ∑ c, (hwWeight e i c : k) * Z i c c) • hwPoly k e := by
  classical
  let φ : k →+* DualNumber k := algebraMap k (DualNumber k)
  let ε : DualNumber k := DualNumber.eps
  let Z' : I → Matrix (Fin n) (Fin n) (DualNumber k) := fun i => (Z i).map φ
  have hu : ∀ i, ((1 + ε • Z') i).BlockTriangular id := by
    intro i a b hab
    have hab' : a ≠ b := fun h => (lt_irrefl a) (h ▸ hab)
    simp only [Pi.add_apply, Pi.one_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, hab', ite_false, zero_add, Z', Matrix.map_apply, hZ i hab, map_zero,
      smul_zero]
  have hε : ε * ε = 0 := DualNumber.eps_mul_eps
  have h1 := subst_one_add_smul ε hε Z' (hwPoly (DualNumber k) e)
  rw [subst_hwPoly _ hu e] at h1
  have hprod : (∏ i, ∏ c, (1 + ε • Z') i c c ^ hwWeight e i c) =
      1 + ε * φ (∑ i, ∑ c, (hwWeight e i c : k) * Z i c c) := by
    simp only [Pi.add_apply, Pi.one_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, Z', Matrix.map_apply]
    simp only [one_add_mul_pow ε _ hε, prod_one_add_mul _ ε hε]
    simp [map_sum, map_mul, φ]
  rw [hprod, add_smul, one_smul, mul_smul] at h1
  have h2 : ε • (φ (∑ i, ∑ c, (hwWeight e i c : k) * Z i c c) • hwPoly (DualNumber k) e) =
      ε • der Z' (hwPoly (DualNumber k) e) := add_left_cancel h1
  rw [← map_hwPoly φ, ← map_der] at h2
  ext α
  have h3 := congrArg
    (fun q : MvPolynomial (Var I n) (DualNumber k) => TrivSqZeroExt.snd (q.coeff α)) h2
  simp only [coeff_smul, coeff_map, smul_eq_mul, DualNumber.snd_mul, DualNumber.fst_eps,
    DualNumber.snd_eps, zero_mul, zero_add, one_mul, ε, φ, TrivSqZeroExt.algebraMap_eq_inl,
    TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl] at h3
  simpa [coeff_smul] using h3.symm

end Minors

section Weights

variable {k : Type*} [CommRing k]

/-- The weight of the variable `x_{i,r,c}` given by `d_i(c)`: it depends on the factor and on
the column only. -/
def colWeight (d : I → Fin n → ℤ) : Var I n → ℤ := fun v => d v.1 v.2.2

theorem isWeightedHomogeneous_minor (d : I → Fin n → ℤ) (i : I) (m : ℕ) (hm : m ≤ n) :
    IsWeightedHomogeneous (colWeight d) (minor k i m hm)
      (∑ c : Fin m, d i (Fin.castLE hm c)) := by
  rw [minor, Matrix.det_apply]
  refine IsWeightedHomogeneous.sum _ _ _ fun σ _ => ?_
  rw [← mem_weightedHomogeneousSubmodule]
  refine Submodule.smul_of_tower_mem _ _ ?_
  rw [mem_weightedHomogeneousSubmodule]
  exact IsWeightedHomogeneous.prod _ _ _ fun r _ => isWeightedHomogeneous_X k _ _

theorem isWeightedHomogeneous_hwPoly [Fintype I] (d : I → Fin n → ℤ) (e : I → Fin n → ℕ) :
    IsWeightedHomogeneous (colWeight d) (hwPoly k e)
      (∑ i, ∑ m : Fin n, e i m • ∑ c : Fin (m + 1), d i (Fin.castLE m.isLt c)) := by
  refine IsWeightedHomogeneous.prod _ _ _ fun i _ => ?_
  refine IsWeightedHomogeneous.prod _ _ _ fun m _ => ?_
  exact (isWeightedHomogeneous_minor (k := k) d i (m + 1) m.isLt).pow _

/-- Euler's identity for integral weights. -/
theorem sum_weight_X_mul_pderiv_int {σ : Type*} [Fintype σ] {w : σ → ℤ}
    {φ : MvPolynomial σ k} {m : ℤ} (h : φ.IsWeightedHomogeneous w m) :
    ∑ i : σ, w i • (X i * pderiv i φ) = m • φ := by
  rw [← mem_weightedHomogeneousSubmodule, weightedHomogeneousSubmodule_eq_finsupp_supported,
    AddMonoidAlgebra.supported_eq_span_single] at h
  refine Submodule.span_induction ?_ ?_ (fun p q _ _ hp hq ↦ ?_) (fun r p _ h ↦ ?_) h
  · rintro _ ⟨s, hs, rfl⟩
    simp_rw [single_eq_monomial, X_mul_pderiv_monomial, ← natCast_zsmul, smul_smul,
      ← Finset.sum_smul]
    congr 1
    rw [Set.mem_ofPred, Finsupp.weight_apply, Finsupp.sum_fintype] at hs
    · rw [← hs]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [nsmul_eq_mul, mul_comm]
    · intro; exact zero_smul _ _
  · simp
  · simp_rw [map_add, left_distrib, smul_add, Finset.sum_add_distrib, hp, hq]
  · simp_rw [(pderiv _).map_smul, mul_smul_comm, smul_comm _ r, ← Finset.smul_sum, h]

variable [Fintype I] [DecidableEq I]

omit [Fintype I] in
theorem der_unit_eq (i : I) (a b : Fin n) (p : MvPolynomial (Var I n) k) :
    der (unit i a b) p = ∑ r, X (i, r, a) * pderiv (i, r, b) p := by
  classical
  have h : der (unit i a b) =
      ∑ r, (X (i, r, a) : MvPolynomial (Var I n) k) • pderiv (R := k) (i, r, b) := by
    apply derivation_ext
    rintro ⟨j, r, c⟩
    rw [der_unit_X, derivation_sum_apply]
    simp only [Derivation.smul_apply, pderiv_X, Pi.single_apply, smul_eq_mul]
    by_cases h : j = i ∧ c = b
    · obtain ⟨rfl, rfl⟩ := h
      rw [Finset.sum_eq_single r]
      · simp
      · intro r' _ hr'
        simp [Ne.symm hr']
      · simp
    · rw [ite_eq_right_iff.mpr (fun h' => absurd h' h)]
      refine (Finset.sum_eq_zero fun r' _ => ?_).symm
      have : ¬ ((j, r, c) = (i, r', b)) := fun h' => h ⟨congrArg Prod.fst h',
        congrArg (fun v => v.2.2) h'⟩
      simp [this]
  rw [h, derivation_sum_apply]
  simp [Derivation.smul_apply, smul_eq_mul]

omit [Fintype I] in
/-- `D_{E^{(i)}_{ab}}` shifts the `d`-weight by `d_i(a) - d_i(b)`. -/
theorem isWeightedHomogeneous_der_unit (d : I → Fin n → ℤ) {p : MvPolynomial (Var I n) k}
    {m : ℤ} (hp : p.IsWeightedHomogeneous (colWeight d) m) (i : I) (a b : Fin n) :
    (der (unit i a b) p).IsWeightedHomogeneous (colWeight d) (m + d i a - d i b) := by
  rw [der_unit_eq]
  refine IsWeightedHomogeneous.sum _ _ _ fun r _ => ?_
  have h1 : (pderiv (i, r, b) p).IsWeightedHomogeneous (colWeight d) (m - d i b) :=
    MvPolynomial.IsWeightedHomogeneous.pderiv hp (by simp [colWeight])
  have h2 := (isWeightedHomogeneous_X k (colWeight d) (i, r, a)).mul h1
  convert h2 using 1
  simp only [colWeight]
  ring

/-- Euler's identity: `D_Z` for the diagonal `Z_i = diag(d_i)` multiplies a polynomial of
`d`-weight `m` by `m`. -/
theorem der_diagonal_of_isWeightedHomogeneous (d : I → Fin n → ℤ) {p : MvPolynomial (Var I n) k}
    {m : ℤ} (hp : p.IsWeightedHomogeneous (colWeight d) m) :
    der (fun i => Matrix.diagonal fun c => (d i c : k)) p = (m : k) • p := by
  classical
  rw [der_apply]
  have h : ∀ v : Var I n, ∑ a, (Matrix.diagonal fun c => (d v.1 c : k)) a v.2.2 •
      ((X (v.1, v.2.1, a) : MvPolynomial (Var I n) k) * pderiv v p) =
      colWeight d v • (X v * pderiv v p) := by
    rintro ⟨j, r, c⟩
    rw [Finset.sum_eq_single c]
    · simp [colWeight, Int.cast_smul_eq_zsmul]
    · intro a _ ha
      simp [Matrix.diagonal_apply_ne _ ha]
    · simp
  simp only [h, sum_weight_X_mul_pderiv_int hp, Int.cast_smul_eq_zsmul]

end Weights

end Langlands.Representation.GLHighestWeight
