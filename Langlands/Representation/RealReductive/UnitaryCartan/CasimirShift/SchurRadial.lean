import Langlands.Representation.Archimedean.MatrixRadialVandermonde
import Langlands.Representation.RankinSelberg.SymmetricAlternantBridge
import Langlands.Representation.RealReductive.UnitaryCartan.CasimirShift.CharacterPowerSum
import Langlands.Representation.RealReductive.UnitaryCartan.CasimirShift.QuadraticPolynomial
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Field.GeomSum
import Mathlib.RingTheory.Localization.FractionRing

/-! # The radial Casimir on Schur polynomials -/

noncomputable section

open Finset MvPolynomial Langlands.Archimedean Langlands.GeneralLinear.Spherical

namespace Langlands.RealReductive.UnitaryCasimir

variable {n : ℕ}

private abbrev EigenvaluePolynomial (n : ℕ) := MvPolynomial (Fin n) ℂ

private abbrev EigenvalueField (n : ℕ) := FractionRing (EigenvaluePolynomial n)

private abbrev toEigenvalueField :
    EigenvaluePolynomial n →ₐ[ℂ] EigenvalueField n :=
  IsScalarTower.toAlgHom ℂ (EigenvaluePolynomial n) (EigenvalueField n)

private def genericEigenvalue (i : Fin n) : EigenvalueField n :=
  toEigenvalueField (X i)

private def polynomialEuler (i : Fin n) :
    Derivation ℂ (EigenvaluePolynomial n) (EigenvaluePolynomial n) :=
  (X i : EigenvaluePolynomial n) • pderiv i

private def polynomialEulerToDual (i : Fin n) :
    EigenvaluePolynomial n →+* DualNumber (EigenvalueField n) where
  toFun p := (toEigenvalueField p, toEigenvalueField (polynomialEuler i p))
  map_one' := TrivSqZeroExt.ext (map_one _) (by simp)
  map_zero' := TrivSqZeroExt.ext (map_zero _) (by simp)
  map_add' p q := TrivSqZeroExt.ext (map_add _ _ _) (by
    change toEigenvalueField (polynomialEuler i (p + q)) =
      toEigenvalueField (polynomialEuler i p) + toEigenvalueField (polynomialEuler i q)
    rw [map_add, map_add])
  map_mul' p q := TrivSqZeroExt.ext (map_mul _ _ _) (by
    change toEigenvalueField (polynomialEuler i (p * q)) =
      toEigenvalueField p * toEigenvalueField (polynomialEuler i q) +
        toEigenvalueField (polynomialEuler i p) * toEigenvalueField q
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
    ring)

private def eulerToDual (i : Fin n) : EigenvalueField n →+* DualNumber (EigenvalueField n) :=
  IsLocalization.lift (M := nonZeroDivisors (EigenvaluePolynomial n))
    (g := polynomialEulerToDual i) fun b =>
      TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (IsLocalization.map_units (EigenvalueField n) b)

private theorem eulerToDual_map (i : Fin n) (p : EigenvaluePolynomial n) :
    eulerToDual i (toEigenvalueField p) = polynomialEulerToDual i p :=
  IsLocalization.lift_eq _ p

private theorem eulerToDual_fst (i : Fin n) (x : EigenvalueField n) :
    (eulerToDual i x).fst = x := by
  let fst := (TrivSqZeroExt.fstHom ℂ (EigenvalueField n) (EigenvalueField n)).toRingHom
  have h : fst.comp (eulerToDual i) = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (EigenvaluePolynomial n))
    apply RingHom.ext
    intro p
    change (eulerToDual i (toEigenvalueField p)).fst = toEigenvalueField p
    rw [eulerToDual_map]
    rfl
  exact RingHom.congr_fun h x

private def euler (i : Fin n) : Derivation ℂ (EigenvalueField n) (EigenvalueField n) :=
  Derivation.mk'
    { toFun := fun x => (eulerToDual i x).snd
      map_add' := fun x y => by rw [map_add, TrivSqZeroExt.snd_add]
      map_smul' := fun c x => by
        have hc : eulerToDual i (algebraMap ℂ (EigenvalueField n) c) =
            TrivSqZeroExt.inl (algebraMap ℂ (EigenvalueField n) c) := by
          rw [← toEigenvalueField.commutes, eulerToDual_map]
          apply TrivSqZeroExt.ext
          · rfl
          · change toEigenvalueField (polynomialEuler i (algebraMap ℂ _ c)) = 0
            rw [Derivation.map_algebraMap, map_zero]
        simp only [RingHom.id_apply, Algebra.smul_def, map_mul, DualNumber.snd_mul,
          hc, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, zero_mul, add_zero] }
    (fun x y => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, DualNumber.snd_mul,
        eulerToDual_fst, smul_eq_mul]
      ring)

private theorem euler_genericEigenvalue (i j : Fin n) :
    euler i (genericEigenvalue j) = if j = i then genericEigenvalue j else 0 := by
  change (eulerToDual i (toEigenvalueField (X j))).snd = _
  rw [eulerToDual_map]
  change toEigenvalueField (polynomialEuler i (X j)) = _
  by_cases h : j = i
  · subst j
    simp [polynomialEuler, genericEigenvalue]
  · simp [polynomialEuler, pderiv_X_of_ne h, h]

private theorem toEigenvalueField_injective :
    Function.Injective (toEigenvalueField (n := n)) :=
  IsFractionRing.injective _ _

private theorem genericEigenvalue_injective :
    Function.Injective (genericEigenvalue (n := n)) :=
  toEigenvalueField_injective.comp X_injective

private theorem genericEigenvalue_isUnit_sub (i j : Fin n) (hij : i ≠ j) :
    IsUnit (genericEigenvalue i - genericEigenvalue j) :=
  (sub_ne_zero.mpr (genericEigenvalue_injective.ne hij)).isUnit

private theorem euler_pow (i j : Fin n) (k : ℕ) :
    euler i (genericEigenvalue j ^ k) =
      if j = i then (k : EigenvalueField n) * genericEigenvalue j ^ k else 0 := by
  by_cases h : j = i
  · simp only [Derivation.leibniz_pow, euler_genericEigenvalue, ite_eq_left h, smul_eq_mul,
      nsmul_eq_mul]
    cases k with
    | zero => simp
    | succ k => rw [Nat.succ_sub_one, pow_succ]
  · simp [Derivation.leibniz_pow, euler_genericEigenvalue, h]

private def genericPowerSum (n : ℕ) (k : ℕ) : EigenvalueField n :=
  ∑ i : Fin n, genericEigenvalue i ^ k

private theorem euler_genericPowerSum (i : Fin n) (k : ℕ) :
    euler i (genericPowerSum n k) = (k : EigenvalueField n) * genericEigenvalue i ^ k := by
  simp only [genericPowerSum, map_sum, euler_pow, sum_ite_eq', mem_univ, ite_true]

private theorem euler_euler_genericPowerSum (i : Fin n) (k : ℕ) :
    euler i (euler i (genericPowerSum n k)) =
      ((k : EigenvalueField n) * k) * genericEigenvalue i ^ k := by
  rw [euler_genericPowerSum, Derivation.leibniz, Derivation.map_natCast,
    smul_eq_mul, smul_zero, add_zero, euler_pow, ite_eq_left rfl, mul_assoc]

private theorem rootPart_genericPowerSum (i j : Fin n) (hij : i ≠ j) (k : ℕ) :
    matrixRadialRootRatio genericEigenvalue i j *
        (euler i (genericPowerSum n k) - euler j (genericPowerSum n k)) =
      ∑ b ∈ range k, (k : EigenvalueField n) *
        (genericEigenvalue i ^ (k - b) * genericEigenvalue j ^ b) := by
  let a := genericEigenvalue (n := n)
  let q := matrixRadialRootRatio a i j
  have hji : a j ≠ a i := genericEigenvalue_injective.ne hij.symm
  have hgeom : a i ^ k - a j ^ k = (a i - a j) * ∑ b ∈ range k, a j ^ b * a i ^ (k - 1 - b) := by
    have h := (eq_div_iff (sub_ne_zero.mpr hji)).mp (geom₂_sum hji k)
    linear_combination h
  rw [euler_genericPowerSum, euler_genericPowerSum]
  change q * ((k : EigenvalueField n) * a i ^ k - k * a j ^ k) = _
  calc
    _ = (k : EigenvalueField n) *
        ((q * (a i - a j)) * ∑ b ∈ range k, a j ^ b * a i ^ (k - 1 - b)) := by
      rw [← mul_sub, hgeom]
      ring
    _ = _ := by
      rw [show q * (a i - a j) = a i from
        matrixRadialRootRatio_mul a genericEigenvalue_isUnit_sub hij, mul_sum, mul_sum]
      apply sum_congr rfl
      intro b hb
      have hb' : k - b = (k - 1 - b) + 1 := by
        have := mem_range.mp hb
        omega
      rw [hb', pow_succ]
      ring

private theorem radial_genericPowerSum (n k : ℕ) :
    matrixRadialQuadratic genericEigenvalue euler (genericPowerSum n k) =
      (k : EigenvalueField n) * ∑ b ∈ range k, genericPowerSum n (k - b) * genericPowerSum n b := by
  let a := genericEigenvalue (n := n)
  let term (i j : Fin n) (b : ℕ) := (k : EigenvalueField n) * (a i ^ (k - b) * a j ^ b)
  have hdiag (i : Fin n) :
      euler i (euler i (genericPowerSum n k)) = ∑ b ∈ range k, term i i b := by
    rw [euler_euler_genericPowerSum]
    trans ∑ _b ∈ range k, (k : EigenvalueField n) * a i ^ k
    · simp [a, mul_assoc, nsmul_eq_mul]
    · apply sum_congr rfl
      intro b hb
      dsimp only [term]
      rw [← pow_add, Nat.sub_add_cancel (mem_range.mp hb).le]
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ b ∈ range k, term i j b := by
      apply sum_congr rfl
      intro i _
      rw [hdiag, add_comm, ← sum_erase_add univ (fun j => ∑ b ∈ range k, term i j b) (mem_univ i)]
      congr 1
      exact sum_congr rfl (fun j hj => rootPart_genericPowerSum i j (mem_erase.mp hj).1.symm k)
    _ = _ := by
      simp_rw [sum_comm (s := (univ : Finset (Fin n))) (t := range k)]
      rw [mul_sum]
      apply sum_congr rfl
      intro b _
      simp only [term, a, genericPowerSum, sum_mul, mul_sum]
      exact sum_comm

private theorem euler_symbol_genericPowerSum (n k l : ℕ) :
    (∑ i : Fin n, euler i (genericPowerSum n k) * euler i (genericPowerSum n l)) =
      ((k : EigenvalueField n) * l) * genericPowerSum n (k + l) := by
  rw [show genericPowerSum n (k + l) = ∑ i : Fin n, genericEigenvalue i ^ (k + l) from rfl,
    mul_sum]
  apply sum_congr rfl
  intro i _
  rw [euler_genericPowerSum, euler_genericPowerSum, pow_add]
  ring

private def alternantMonomial (μ : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    EigenvalueField n :=
  ∏ j, genericEigenvalue (σ j) ^ μ j

private theorem euler_alternantMonomial (μ : Fin n → ℕ) (i : Fin n)
    (σ : Equiv.Perm (Fin n)) :
    euler i (alternantMonomial μ σ) = (μ (σ.symm i) : EigenvalueField n) * alternantMonomial μ σ := by
  let a := genericEigenvalue (n := n)
  let b (j : Fin n) : EigenvalueField n := if σ j = i then (μ j : EigenvalueField n) else 0
  have h (s : Finset (Fin n)) :
      euler i (∏ j ∈ s, a (σ j) ^ μ j) = (∑ j ∈ s, b j) * (∏ j ∈ s, a (σ j) ^ μ j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [prod_insert hj, sum_insert hj, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih,
        show euler i (a (σ j) ^ μ j) = b j * a (σ j) ^ μ j by
          rw [euler_pow]
          split_ifs with hji <;> simp [a, b, hji]]
      ring
  rw [alternantMonomial, h]
  congr 1
  have hi (j : Fin n) : σ j = i ↔ j = σ.symm i := σ.eq_symm_apply.symm
  simp only [b, hi, sum_ite_eq', mem_univ, ite_true]

private def eigenvalueAlternant (μ : Fin n → ℕ) : EigenvalueField n :=
  (Matrix.of fun i j : Fin n => genericEigenvalue i ^ μ j).det

private theorem eigenvalueAlternant_eq_sum (μ : Fin n → ℕ) :
    eigenvalueAlternant μ =
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : EigenvalueField n) * alternantMonomial μ σ := by
  simp only [eigenvalueAlternant, Matrix.det_apply', Matrix.of_apply, alternantMonomial]

private theorem euler_int_mul (i : Fin n) (c : ℤ) (f : EigenvalueField n) :
    euler i ((c : EigenvalueField n) * f) = (c : EigenvalueField n) * euler i f := by
  rw [Derivation.leibniz, Derivation.map_intCast, smul_eq_mul, smul_zero, add_zero]

private theorem cartan_alternant (μ : Fin n → ℕ) :
    matrixCartanQuadratic euler (eigenvalueAlternant μ) =
      (∑ j : Fin n, ((μ j : EigenvalueField n) ^ 2 - ((n : EigenvalueField n) - 1) * (μ j))) *
        eigenvalueAlternant μ := by
  have hsecond (i : Fin n) (σ : Equiv.Perm (Fin n)) :
      euler i (euler i (alternantMonomial μ σ)) =
        (μ (σ.symm i) : EigenvalueField n) ^ 2 * alternantMonomial μ σ := by
    rw [euler_alternantMonomial, Derivation.leibniz, Derivation.map_natCast, smul_eq_mul,
      smul_zero, add_zero, euler_alternantMonomial, pow_two, mul_assoc]
  let c (σ : Equiv.Perm (Fin n)) : EigenvalueField n := (Equiv.Perm.sign σ : ℤ)
  let e (j : Fin n) : EigenvalueField n := (μ j : EigenvalueField n) ^ 2 - (n - 1) * (μ j)
  have hterm (i : Fin n) (σ : Equiv.Perm (Fin n)) :
      c σ * euler i (euler i (alternantMonomial μ σ)) -
          ((n : EigenvalueField n) - 1) * (c σ * euler i (alternantMonomial μ σ)) =
        c σ * (e (σ.symm i) * alternantMonomial μ σ) := by
    rw [hsecond, euler_alternantMonomial]
    dsimp only [e]
    ring
  dsimp only [c] at hterm
  simp only [eigenvalueAlternant_eq_sum, matrixCartanQuadratic, map_sum,
    euler_int_mul, mul_sum, ← sum_sub_distrib, hterm]
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  rw [← mul_sum, ← sum_mul, Equiv.sum_comp σ.symm e]
  ring

private def totalEuler (n : ℕ) : Derivation ℂ (EigenvalueField n) (EigenvalueField n) :=
  ∑ i : Fin n, euler i

private theorem sum_derivation_apply {I : Type*} (s : Finset I)
    (D : I → Derivation ℂ (EigenvalueField n) (EigenvalueField n)) (f : EigenvalueField n) :
    (∑ i ∈ s, D i) f = ∑ i ∈ s, D i f :=
  map_sum ({ toFun := fun D => D f, map_zero' := rfl, map_add' := fun _ _ => rfl } :
    Derivation ℂ (EigenvalueField n) (EigenvalueField n) →+ EigenvalueField n) _ _

private theorem totalEuler_apply (f : EigenvalueField n) :
    totalEuler n f = ∑ i : Fin n, euler i f :=
  sum_derivation_apply _ _ _

private theorem totalEuler_alternant (μ : Fin n → ℕ) :
    totalEuler n (eigenvalueAlternant μ) = (∑ j, (μ j : EigenvalueField n)) * eigenvalueAlternant μ := by
  rw [totalEuler_apply]
  simp only [eigenvalueAlternant_eq_sum, map_sum, euler_int_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  rw [← mul_sum]
  simp only [euler_alternantMonomial, ← sum_mul]
  rw [Equiv.sum_comp σ.symm (fun j => (μ j : EigenvalueField n))]
  ring

private def schurExponent {r : ℕ} (α : Fin (r + 1) → ℤ) (j : Fin (r + 1)) : ℕ :=
  (α j.rev - (j.rev : ℤ) + r).toNat

private theorem schurExponent_cast {r : ℕ} (α : Fin (r + 1) → ℤ) (hα : ∀ i, 0 ≤ α i)
    (j : Fin (r + 1)) :
    (schurExponent α j : ℤ) = α j.rev + j.val := by
  have hrev := j.rev_add_cast
  have hαj := hα j.rev
  rw [schurExponent, Int.toNat_of_nonneg (by omega)]
  omega

private theorem schur_mul_vandermonde {r : ℕ} (α : Fin (r + 1) → ℤ) (hα : ∀ i, 0 ≤ α i) :
    toEigenvalueField (jacobiTrudi ℂ α) * (Matrix.vandermonde genericEigenvalue).det =
      eigenvalueAlternant (schurExponent α) := by
  have h (β : Fin (r + 1) → ℤ) : eigenvalueAlternant (schurExponent β) =
      ((Equiv.Perm.sign (Fin.revPerm (n := r + 1)) : ℤ) : EigenvalueField (r + 1)) *
        toEigenvalueField (alternantMatrix ℂ β).det := by
    let M := (toEigenvalueField (n := r + 1)).toRingHom.mapMatrix (alternantMatrix ℂ β)
    have hM : (Matrix.of fun i j : Fin (r + 1) => genericEigenvalue i ^ schurExponent β j) =
        M.transpose.submatrix id Fin.revPerm := by
      ext i j
      simp [M, alternantMatrix, schurExponent, genericEigenvalue]
    rw [eigenvalueAlternant, hM, Matrix.det_permute', Matrix.det_transpose]
    rw [show M.det = toEigenvalueField (alternantMatrix ℂ β).det from (AlgHom.map_det _ _).symm]
  have hzero : schurExponent (0 : Fin (r + 1) → ℤ) = fun j => j.val := by
    funext j
    have := schurExponent_cast (0 : Fin (r + 1) → ℤ) (fun _ => le_rfl) j
    simpa using this
  have hbase := h (0 : Fin (r + 1) → ℤ)
  rw [hzero] at hbase
  change (Matrix.vandermonde genericEigenvalue).det = _ at hbase
  have hm := congrArg (toEigenvalueField (n := r + 1)) (jacobiTrudi_mul_baseAlternant α hα)
  rw [map_mul] at hm
  rw [h α, hbase, ← hm, mul_left_comm]

/-- The integral Casimir eigenvalue in one factor, in zero-based weight coordinates. -/
def weightCasimir (α : Fin n → ℤ) : ℤ :=
  ∑ j : Fin n, α j * (α j + n - 1 - 2 * j.val)

private theorem cartanEigenvalue_schurExponent {r : ℕ} (α : Fin (r + 1) → ℤ)
    (hα : ∀ i, 0 ≤ α i) :
    (∑ j : Fin (r + 1), ((schurExponent α j : EigenvalueField (r + 1)) ^ 2 -
      (((r + 1 : ℕ) : EigenvalueField (r + 1)) - 1) * (schurExponent α j))) =
      matrixVandermondeEigenvalue (EigenvalueField (r + 1)) (r + 1) +
        (weightCasimir α : EigenvalueField (r + 1)) := by
  let K := EigenvalueField (r + 1)
  simp only [matrixVandermondeEigenvalue, weightCasimir, Int.cast_sum, Int.cast_mul,
    Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_one, Int.cast_ofNat]
  rw [
    ← Equiv.sum_comp Fin.revPerm
      (fun j : Fin (r + 1) => (α j : K) * ((α j : K) + ((r + 1 : ℕ) : K) - 1 - 2 * j.val)),
    ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have hm : (schurExponent α j : K) = (α j.rev : K) + (j.val : K) := by
    exact_mod_cast schurExponent_cast α hα j
  have hj : (j.rev.val : K) + (j.val : K) = (r : K) := by exact_mod_cast j.rev_add_cast
  simp only [Fin.revPerm_apply, Nat.cast_add, Nat.cast_one]
  rw [hm]
  linear_combination (2 * (α j.rev : K)) * hj

private theorem genericVandermonde_ne_zero (n : ℕ) :
    (Matrix.vandermonde (genericEigenvalue (n := n))).det ≠ 0 :=
  Matrix.det_vandermonde_ne_zero_iff.mpr genericEigenvalue_injective

private theorem radial_jacobiTrudi (α : Fin n → ℤ) (hα : ∀ i, 0 ≤ α i) :
    matrixRadialQuadratic genericEigenvalue euler (toEigenvalueField (jacobiTrudi ℂ α)) =
      (weightCasimir α : EigenvalueField n) * toEigenvalueField (jacobiTrudi ℂ α) := by
  cases n with
  | zero => simp [matrixRadialQuadratic, weightCasimir]
  | succ r =>
    let f := toEigenvalueField (jacobiTrudi ℂ α)
    let δ := (Matrix.vandermonde (genericEigenvalue (n := r + 1))).det
    let c := matrixVandermondeEigenvalue (EigenvalueField (r + 1)) (r + 1)
    have h := matrixRadialVandermonde genericEigenvalue euler genericEigenvalue_isUnit_sub
      euler_genericEigenvalue f
    change matrixCartanQuadratic euler (δ * f) =
      δ * (matrixRadialQuadratic genericEigenvalue euler f + _ * f) at h
    rw [mul_comm δ f, show f * δ = _ from schur_mul_vandermonde α hα, cartan_alternant,
      cartanEigenvalue_schurExponent α hα, ← schur_mul_vandermonde α hα] at h
    change (c + (weightCasimir α : EigenvalueField (r + 1))) * (f * δ) =
      δ * (matrixRadialQuadratic genericEigenvalue euler f + c * f) at h
    have hc := mul_left_cancel₀ (genericVandermonde_ne_zero (r + 1))
      (show δ * ((c + (weightCasimir α : EigenvalueField (r + 1))) * f) =
        δ * (matrixRadialQuadratic genericEigenvalue euler f + c * f) by rw [← h]; ring)
    linear_combination -hc

private theorem totalEuler_jacobiTrudi (α : Fin n → ℤ) (hα : ∀ i, 0 ≤ α i) :
    totalEuler n (toEigenvalueField (jacobiTrudi ℂ α)) =
      (∑ j, (α j : EigenvalueField n)) * toEigenvalueField (jacobiTrudi ℂ α) := by
  cases n with
  | zero => simp [totalEuler_apply]
  | succ r =>
    let K := EigenvalueField (r + 1)
    let f := toEigenvalueField (jacobiTrudi ℂ α)
    let δ := (Matrix.vandermonde (genericEigenvalue (n := r + 1))).det
    have hδ : eigenvalueAlternant (fun j : Fin (r + 1) => j.val) = δ := rfl
    have h := totalEuler_alternant (schurExponent α)
    rw [← schur_mul_vandermonde α hα] at h
    change totalEuler (r + 1) (f * δ) = (∑ j, (schurExponent α j : K)) * (f * δ) at h
    have hc (j : Fin (r + 1)) : (schurExponent α j : K) = (α j.rev : K) + j.val := by
      exact_mod_cast schurExponent_cast α hα j
    simp only [Derivation.leibniz, smul_eq_mul, hc, sum_add_distrib] at h
    rw [show totalEuler (r + 1) δ = (∑ j : Fin (r + 1), (j.val : K)) * δ by
      rw [← hδ, totalEuler_alternant],
      show (∑ j : Fin (r + 1), (α j.rev : K)) = ∑ j, (α j : K) from
        Equiv.sum_comp Fin.revPerm (fun j => (α j : K))] at h
    have hcancel := mul_left_cancel₀ (genericVandermonde_ne_zero (r + 1))
      (show δ * totalEuler (r + 1) f = δ * ((∑ j, (α j : K)) * f) by linear_combination h)
    exact hcancel

section PowerSumOperators

variable {A B : Type*} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

/-- The quadratic radial chain rule written in terms of formal or specialized power sums. -/
def powerSumRadial (P : ℕ → A) (Q : MvPolynomial (Fin n) ℂ) : A :=
  let x (a : Fin n) := P (a.val + 1)
  (∑ a : Fin n, aeval x (pderiv a Q) *
    ((a.val + 1 : ℕ) * ∑ b ∈ range (a.val + 1), P (a.val + 1 - b) * P b)) +
    ∑ a : Fin n, ∑ b : Fin n, aeval x (pderiv b (pderiv a Q)) *
      (((a.val + 1 : ℕ) : A) * (b.val + 1 : ℕ) * P (a.val + 1 + (b.val + 1)))

/-- The chain rule for total Euler differentiation on a power-sum expression. -/
def powerSumEuler (P : ℕ → A) (Q : MvPolynomial (Fin n) ℂ) : A :=
  let x (a : Fin n) := P (a.val + 1)
  ∑ a : Fin n, aeval x (pderiv a Q) * ((a.val + 1 : ℕ) * P (a.val + 1))

private theorem map_powerSumRadial (f : A →ₐ[ℂ] B) (P : ℕ → A) (Q : MvPolynomial (Fin n) ℂ) :
    f (powerSumRadial P Q) = powerSumRadial (f ∘ P) Q := by
  simp only [powerSumRadial, map_add, map_sum, map_mul, map_natCast, comp_aeval_apply,
    Function.comp_apply]

private theorem map_powerSumEuler (f : A →ₐ[ℂ] B) (P : ℕ → A) (Q : MvPolynomial (Fin n) ℂ) :
    f (powerSumEuler P Q) = powerSumEuler (f ∘ P) Q := by
  simp only [powerSumEuler, map_sum, map_mul, map_natCast, comp_aeval_apply, Function.comp_apply]

end PowerSumOperators

private def radialRoot (n : ℕ) : Derivation ℂ (EigenvalueField n) (EigenvalueField n) :=
  ∑ i : Fin n, ∑ j ∈ univ.erase i, matrixRadialRootRatio genericEigenvalue i j • (euler i - euler j)

private theorem radial_eq_quadratic_add_root (f : EigenvalueField n) :
    matrixRadialQuadratic genericEigenvalue euler f =
      quadraticDerivation euler (fun _ => 1) f + radialRoot n f := by
  simp only [matrixRadialQuadratic, quadraticDerivation, radialRoot, sum_derivation_apply,
    Derivation.smul_apply, Derivation.sub_apply, smul_eq_mul, sum_add_distrib, one_mul]

private theorem radial_aeval (Q : EigenvaluePolynomial n) :
    matrixRadialQuadratic genericEigenvalue euler
      (aeval (fun a : Fin n => genericPowerSum n (a.val + 1)) Q) =
        powerSumRadial (genericPowerSum n) Q := by
  rw [radial_eq_quadratic_add_root, sum_weighted_derivation_sq_aeval, derivation_aeval_eq_sum,
    add_right_comm, ← sum_add_distrib]
  simp only [powerSumRadial, ← mul_add, ← radial_eq_quadratic_add_root, one_mul,
    radial_genericPowerSum, euler_symbol_genericPowerSum]

private theorem totalEuler_aeval (Q : EigenvaluePolynomial n) :
    totalEuler n (aeval (fun a : Fin n => genericPowerSum n (a.val + 1)) Q) =
      powerSumEuler (genericPowerSum n) Q := by
  have h (k : ℕ) : totalEuler n (genericPowerSum n k) = (k : EigenvalueField n) * genericPowerSum n k := by
    rw [totalEuler_apply]
    simp only [euler_genericPowerSum]
    simp only [genericPowerSum, mul_sum]
  rw [derivation_aeval_eq_sum]
  simp only [h, powerSumEuler]

private theorem toEigenvalueField_psum (k : ℕ) :
    toEigenvalueField (psum (Fin n) ℂ k) = genericPowerSum n k := by
  simp only [psum, genericPowerSum, genericEigenvalue, map_sum, map_pow]

private theorem toEigenvalueField_comp_psum :
    ⇑(toEigenvalueField (n := n)) ∘ psum (Fin n) ℂ = genericPowerSum n :=
  funext toEigenvalueField_psum

private theorem toEigenvalueField_substitution (Q : EigenvaluePolynomial n) :
    toEigenvalueField (powerSumSubstitution Q) =
      aeval (fun a : Fin n => genericPowerSum n (a.val + 1)) Q := by
  rw [powerSumSubstitution, comp_aeval_apply]
  simp only [toEigenvalueField_psum]

private theorem aeval_comp_psum (z : Fin n → ℂ) :
    ⇑(aeval z) ∘ psum (Fin n) ℂ = fun k => ∑ j, z j ^ k := by
  funext k
  simp only [Function.comp_apply, psum, map_sum, map_pow, aeval_X]

private theorem aeval_powerSumSubstitution (Q : EigenvaluePolynomial n) (z : Fin n → ℂ) :
    aeval z (powerSumSubstitution Q) = aeval (fun a : Fin n => ∑ j, z j ^ (a.val + 1)) Q := by
  simpa only [aeval_eq_eval] using eval_powerSumSubstitution Q z

/-- Any power-sum expression for a Jacobi–Trudi polynomial satisfies the radial eigenvalue
identity at every specialization of the eigenvalues. -/
theorem powerSumRadial_jacobiTrudi (α : Fin n → ℤ) (hα : ∀ i, 0 ≤ α i)
    (Q : MvPolynomial (Fin n) ℂ) (hQ : powerSumSubstitution Q = jacobiTrudi ℂ α) (z : Fin n → ℂ) :
    powerSumRadial (fun k => ∑ j, z j ^ k) Q =
      (weightCasimir α : ℂ) * aeval (fun a : Fin n => ∑ j, z j ^ (a.val + 1)) Q := by
  have h : powerSumRadial (psum (Fin n) ℂ) Q =
      (weightCasimir α : EigenvaluePolynomial n) * powerSumSubstitution Q := by
    apply toEigenvalueField_injective
    rw [map_powerSumRadial, map_mul, map_intCast, toEigenvalueField_substitution,
      toEigenvalueField_comp_psum]
    rw [← radial_aeval, ← toEigenvalueField_substitution, hQ, radial_jacobiTrudi α hα]
  simpa only [map_powerSumRadial, aeval_comp_psum, map_mul, map_intCast,
    aeval_powerSumSubstitution] using congrArg (aeval z) h

/-- Total Euler differentiation of a Jacobi–Trudi polynomial multiplies it by its weight sum.
The identity in power-sum coordinates holds at every eigenvalue specialization. -/
theorem powerSumEuler_jacobiTrudi (α : Fin n → ℤ) (hα : ∀ i, 0 ≤ α i)
    (Q : MvPolynomial (Fin n) ℂ) (hQ : powerSumSubstitution Q = jacobiTrudi ℂ α) (z : Fin n → ℂ) :
    powerSumEuler (fun k => ∑ j, z j ^ k) Q =
      (∑ j, (α j : ℂ)) * aeval (fun a : Fin n => ∑ j, z j ^ (a.val + 1)) Q := by
  have h : powerSumEuler (psum (Fin n) ℂ) Q =
      (∑ j, (α j : EigenvaluePolynomial n)) * powerSumSubstitution Q := by
    apply toEigenvalueField_injective
    rw [map_powerSumEuler, map_mul, map_sum, toEigenvalueField_substitution,
      toEigenvalueField_comp_psum]
    simp only [map_intCast]
    rw [← totalEuler_aeval, ← toEigenvalueField_substitution, hQ, totalEuler_jacobiTrudi α hα]
  simpa only [map_powerSumEuler, aeval_comp_psum, map_sum, map_mul, map_intCast,
    aeval_powerSumSubstitution] using congrArg (aeval z) h

end Langlands.RealReductive.UnitaryCasimir
