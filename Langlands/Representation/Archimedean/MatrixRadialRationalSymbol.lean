import Langlands.Algebra.RationalEulerKernel
import Langlands.Representation.Archimedean.MatrixRadialLaxCommutation
import Mathlib.RingTheory.Derivation.Lie
import WeilConjectures.RingTheory.Derivation.Localization

/-! # The rational symbol of the normalized radial recursion -/

noncomputable section

open Finset MvPolynomial

namespace Langlands

variable {σ F : Type*} [Field F]

local notation "A" => MvPolynomial σ F
local notation "K" => FractionRing (MvPolynomial σ F)
local notation "ι" => algebraMap A K

private def polynomialEulerInFractionField (i : σ) : A →+ K :=
  (ι).toAddMonoidHom.comp (mvPolynomialEuler i).toLinearMap.toAddMonoidHom

private theorem polynomialEulerInFractionField_mul (i : σ) (p q : A) :
    polynomialEulerInFractionField i (p * q) =
      RingHom.id K (ι p) • polynomialEulerInFractionField i q +
        RingHom.id K (ι q) • polynomialEulerInFractionField i p := by
  simp [polynomialEulerInFractionField, smul_eq_mul]

private def fractionEulerAddHom (i : σ) : K →+ K :=
  IsLocalization.extendDerivation (nonZeroDivisors A) (RingHom.id K)
    (polynomialEulerInFractionField i) (polynomialEulerInFractionField_mul i)

private theorem fractionEulerAddHom_mul (i : σ) (x y : K) :
    fractionEulerAddHom i (x * y) =
      x • fractionEulerAddHom i y + y • fractionEulerAddHom i x :=
  IsLocalization.extendDerivation_mul (nonZeroDivisors A) (RingHom.id K)
    (polynomialEulerInFractionField i) (polynomialEulerInFractionField_mul i) x y

private theorem fractionEulerAddHom_algebraMap (i : σ) (p : A) :
    fractionEulerAddHom i (ι p) = ι (mvPolynomialEuler i p) :=
  IsLocalization.extendDerivation_algebraMap (nonZeroDivisors A) (RingHom.id K)
    (polynomialEulerInFractionField i) (polynomialEulerInFractionField_mul i) p

/-- The extension of the polynomial Euler derivation to the fraction field. -/
def fractionEuler (i : σ) : Derivation F K K :=
  Derivation.mk'
    { fractionEulerAddHom i with
      map_smul' := fun c x => by
        change fractionEulerAddHom i (c • x) = c • fractionEulerAddHom i x
        have h : fractionEulerAddHom i (algebraMap F K c) = 0 := by
          rw [IsScalarTower.algebraMap_apply F A K, fractionEulerAddHom_algebraMap,
            Derivation.map_algebraMap, map_zero]
        rw [Algebra.smul_def c x, fractionEulerAddHom_mul, h, smul_zero, add_zero,
          smul_eq_mul, Algebra.smul_def c] }
    (fractionEulerAddHom_mul i)

theorem fractionEuler_algebraMap (i : σ) (p : A) :
    fractionEuler i (ι p) = ι (mvPolynomialEuler i p) :=
  fractionEulerAddHom_algebraMap i p

theorem fractionEuler_X [DecidableEq σ] (i j : σ) :
    fractionEuler i (ι (X j)) = if j = i then ι (X j) else 0 := by
  rw [fractionEuler_algebraMap, mvPolynomialEuler_X]
  split_ifs <;> simp only [map_zero]

theorem fractionEuler_commute (i j : σ) :
    Function.Commute (fractionEuler (F := F) i) (fractionEuler (F := F) j) := by
  let E := ⁅fractionEuler (F := F) i, fractionEuler (F := F) j⁆
  have h : (E : K → K) = (0 : Derivation F K K) := by
    apply IsLocalization.derivation_ext (nonZeroDivisors A) (RingHom.id K)
    · exact E.leibniz
    · exact (0 : Derivation F K K).leibniz
    · intro p
      simp only [E, Derivation.commutator_apply, fractionEuler_algebraMap,
        Derivation.zero_apply, sub_eq_zero]
      congr 1
      ext d
      simp only [mvPolynomialEuler_coeff]
      ring
  intro z
  exact sub_eq_zero.mp (congrFun h z)

namespace Archimedean

variable {n : ℕ} (k : Type*) [Field k]

/-- The coefficient field in the independent spectral variables. -/
abbrev MatrixRadialSpectralField := FractionRing (MvPolynomial (Fin n) k)

/-- The field in the Cartan variables over the spectral coefficient field. -/
abbrev MatrixRadialRationalField :=
  FractionRing (MvPolynomial (Fin n) (MatrixRadialSpectralField (n := n) k))

local notation "F₀" => MatrixRadialSpectralField (n := n) k
local notation "K₀" => MatrixRadialRationalField (n := n) k

/-- The Cartan variables embedded in the rational function field. -/
def matrixRadialRationalCoordinate (i : Fin n) : K₀ :=
  algebraMap (MvPolynomial (Fin n) F₀) K₀ (X i)

/-- The independent spectral variables in the coefficient field. -/
def matrixRadialSpectralCoordinate (i : Fin n) : F₀ :=
  algebraMap (MvPolynomial (Fin n) k) F₀ (X i)

/-- The shifted Euler operator \(D_i+Y_i\) on the rational function field. -/
def matrixRadialShiftedEuler (i : Fin n) : Module.End F₀ K₀ :=
  (fractionEuler i).toLinearMap + matrixRadialSpectralCoordinate k i • LinearMap.id

theorem matrixRadialShiftedEuler_apply (i : Fin n) (z : K₀) :
    matrixRadialShiftedEuler k i z =
      fractionEuler i z + matrixRadialSpectralCoordinate k i • z := rfl

private theorem matrixRadialShiftedEuler_mul (i : Fin n) (x f : K₀) :
    matrixRadialShiftedEuler k i (x * f) =
      fractionEuler i x * f + x * matrixRadialShiftedEuler k i f := by
  have hsmul (c : F₀) (z : K₀) := Algebra.smul_def c z
  simp only [matrixRadialShiftedEuler_apply, Derivation.leibniz, smul_eq_mul, hsmul]
  ring

private theorem matrixRadialShiftedEuler_commute (i j : Fin n) :
    Commute (matrixRadialShiftedEuler k i) (matrixRadialShiftedEuler k j) := by
  show matrixRadialShiftedEuler k i * matrixRadialShiftedEuler k j = _
  ext z
  simp only [Module.End.mul_apply, matrixRadialShiftedEuler_apply, map_add, map_smul]
  rw [fractionEuler_commute i j z]
  simp only [Algebra.smul_def]
  ring

private def spectralShift (i : Fin n) : F₀ :=
  2 * matrixRadialSpectralCoordinate k i - ((n : F₀) - 1)

private def quadraticEigenvalue : F₀ :=
  ∑ i, ((matrixRadialSpectralCoordinate k i) ^ 2 -
    ((n : F₀) - 1) * matrixRadialSpectralCoordinate k i)

private theorem quadratic_expand (z : K₀) :
    matrixRadialLaxQuadratic (matrixRadialShiftedEuler (n := n) k) z =
      (∑ i, (fractionEuler i (fractionEuler i z) +
        algebraMap F₀ K₀ (spectralShift k i) * fractionEuler i z)) +
        quadraticEigenvalue (n := n) k • z := by
  simp only [matrixRadialLaxQuadratic, quadraticEigenvalue, LinearMap.sum_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, pow_two, Module.End.mul_apply, sum_smul,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [matrixRadialShiftedEuler_apply, map_add, map_smul]
  have hsmul (c : F₀) (w : K₀) := Algebra.smul_def c w
  simp only [spectralShift, hsmul, map_sub, map_mul, map_one, map_ofNat, map_natCast]
  ring

private theorem spectralShift_nonresonant [CharZero k] (e : Fin n → ℤ)
    (h : (∑ i, ((e i : F₀) ^ 2 + spectralShift k i * (e i : F₀))) = 0) : e = 0 := by
  let p : MvPolynomial (Fin n) k := ∑ i,
    (C ((e i : k) ^ 2 - ((n : k) - 1) * (e i : k)) + C (2 * (e i : k)) * X i)
  have hp : p = 0 := by
    apply IsFractionRing.injective (MvPolynomial (Fin n) k) F₀
    rw [map_zero, ← h]
    simp only [p, map_sum]
    apply sum_congr rfl
    intro i _
    simp only [map_add, map_mul, spectralShift, matrixRadialSpectralCoordinate,
      map_pow, map_sub, map_natCast, map_intCast, map_ofNat, map_one]
    ring
  funext j
  let d : Fin n →₀ ℕ := Finsupp.single j 1
  have hd : d ≠ 0 := Finsupp.single_eq_zero.not.mpr one_ne_zero
  have hcoeff := congrArg (fun q : MvPolynomial (Fin n) k => q.coeff d) hp
  simp only [p, coeff_sum, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    coeff_C_of_ne_zero hd, zero_add, coeff_C_mul,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, coeff_X, d, Finsupp.single_eq_single_iff,
    and_true, one_ne_zero, and_false, or_false, mul_ite, mul_one, mul_zero] at hcoeff
  have hz : (2 : k) * (e j : k) = 0 := by
    simpa [eq_comm] using hcoeff
  exact_mod_cast (mul_eq_zero.mp hz).resolve_left two_ne_zero

/-- Over a characteristic-zero field, the symbol obtained by applying the
normalized recursion to \(1\) is constant in the Cartan variables. -/
def MatrixRadialRationalSymbolStatement [CharZero k] : Prop :=
  ∀ r : ℕ, ∃ c : F₀,
    matrixRadialLaxPowerSum (matrixRadialRationalCoordinate (n := n) k)
      (matrixRadialShiftedEuler k) r 1 = algebraMap F₀ K₀ c

set_option maxHeartbeats 600000 in
theorem matrixRadialRationalSymbol [CharZero k] :
    MatrixRadialRationalSymbolStatement (n := n) k := by
  intro r
  let a := matrixRadialRationalCoordinate (n := n) k
  let P := matrixRadialShiftedEuler (n := n) k
  have ha : Function.Injective a :=
    (IsFractionRing.injective (MvPolynomial (Fin n) F₀) K₀).comp X_injective
  have hD (i j : Fin n) : fractionEuler i (a j) =
      if j = i then a j else 0 := fractionEuler_X i j
  have hQ := matrixRadialLaxPowerSum_commute a (fun i => fractionEuler i) P ha hD
    (matrixRadialShiftedEuler_mul k) (matrixRadialShiftedEuler_commute k) r (1 : K₀)
  let c := quadraticEigenvalue (n := n) k
  have h1 : matrixRadialLaxQuadratic P 1 = c • (1 : K₀) := by
    simp [P, c, quadratic_expand]
  have hscalar : matrixRadialLaxPowerSum a P r (c • (1 : K₀)) =
      c • matrixRadialLaxPowerSum a P r 1 := by
    simp only [matrixRadialLaxPowerSum]
    have heq : (fun _ : Fin n => c • (1 : K₀)) = c • (fun _ : Fin n => (1 : K₀)) := rfl
    rw [heq, map_smul]
    simp only [Pi.smul_apply, smul_sum]
  rw [h1, hscalar] at hQ
  change matrixRadialLaxQuadratic (matrixRadialShiftedEuler k) _ = _ at hQ
  rw [quadratic_expand, add_eq_right] at hQ
  exact rationalEulerKernel MonomialOrder.lex (fun i => fractionEuler i) (spectralShift k)
    hD (spectralShift_nonresonant k) _ hQ

end Archimedean
end Langlands
