import Langlands.AbelianScheme.FieldSurjectiveEndomorphismIsogenyProof
import Langlands.AbelianScheme.IsogenyActionDescent
import Langlands.AbelianScheme.PolarizedFiniteLevel.CubicFibreCohomologyProof
import Langlands.AlgebraicGeometry.Picard.MumfordRosatiMixedEulerTraceReduction
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-!
# Integer multiples from integral elements

An integral element has a polynomial annihilator whose first nonzero
coefficient becomes a scalar factor after cancelling a power of the element.
This bounds the degrees of isogenies that arise from a fixed order element.
-/

universe u v

open CategoryTheory AlgebraicGeometry Polynomial

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.Picard
open PolarizedFiniteLevel Rosati.MumfordTraceReduction

/-- Every element of a finite integer algebra satisfies a relation that gives a
nonzero scalar factor in any representation where the element can be cancelled. -/
theorem exists_mul_sub_int_annihilated {O : Type*} [Ring O]
    [Module.Finite ℤ O] (b : O) :
    ∃ (m : ℤ) (c : O), m ≠ 0 ∧ ∃ k : ℕ, (c * b - (m : O)) * b ^ k = 0 := by
  obtain ⟨P, hPmonic, hP⟩ := IsIntegral.of_finite ℤ b
  change aeval b P = 0 at hP
  obtain ⟨Q, hPQ, hQ⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hPmonic.ne_zero 0
  have hQ0 : Q.coeff 0 ≠ 0 := by
    simpa only [C_0, sub_zero, X_dvd_iff] using hQ
  refine ⟨-Q.coeff 0, aeval b Q.divX, neg_ne_zero.mpr hQ0, P.rootMultiplicity 0, ?_⟩
  have hPQ' : P = Q * (X - C 0) ^ P.rootMultiplicity 0 := hPQ.trans (mul_comm _ _)
  have hQ' : Q = Q.divX * X + C (Q.coeff 0) := by
    rw [mul_comm Q.divX X, X_mul_divX_add]
  rw [hPQ', C_0, sub_zero, aeval_mul, aeval_X_pow, hQ', aeval_add, aeval_mul,
    aeval_X, aeval_C] at hP
  simpa only [Int.cast_neg, sub_neg_eq_add, eq_intCast] using hP

/-- The absolute value of a scalar supplied by an annihilator of `b`.
Integer multiplication by this number factors through every image of `b`
that is an isogeny. -/
noncomputable def integralOrderIsogenyMultiplier {O : Type*} [Ring O]
    [Module.Finite ℤ O] (b : O) : ℕ :=
  (exists_mul_sub_int_annihilated b).choose.natAbs

theorem integralOrderIsogenyMultiplier_pos {O : Type*} [Ring O]
    [Module.Finite ℤ O] (b : O) : 0 < integralOrderIsogenyMultiplier b :=
  Int.natAbs_pos.mpr (exists_mul_sub_int_annihilated b).choose_spec.choose_spec.1

/-- In every representation with cancellation on the right by the image of
`b`, that image divides the chosen positive scalar on the right. -/
theorem integralOrderIsogenyMultiplier_factor {O : Type*} [Ring O]
    [Module.Finite ℤ O] (b : O) :
    ∃ c : O, ∀ {R : Type*} [Ring R] (ρ : O →+* R),
      Function.Injective (fun y : R => y * ρ b) →
        ρ c * ρ b = ((integralOrderIsogenyMultiplier b : ℤ) : R) := by
  let m := (exists_mul_sub_int_annihilated b).choose
  obtain ⟨c, _, k, hk⟩ := (exists_mul_sub_int_annihilated b).choose_spec
  refine ⟨(m.sign : O) * c, fun {R} _ ρ hρ => ?_⟩
  have hcancel (y : R) (n : ℕ) (h : y * ρ b ^ n = 0) : y = 0 := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      apply ih
      apply hρ
      simpa only [pow_succ, mul_assoc, zero_mul] using h
  have hscalar : ρ c * ρ b = (m : R) := by
    apply sub_eq_zero.mp
    apply hcancel _ k
    simpa only [map_mul, map_pow, map_sub, map_intCast, map_zero] using congrArg ρ hk
  change ρ ((m.sign : O) * c) * ρ b = ((m.natAbs : ℤ) : R)
  rw [map_mul, map_intCast, mul_assoc, hscalar, ← Int.cast_mul, Int.sign_mul_self_eq_natAbs]

/-- The native degree of an isogeny induced by a given element of a finite
integer algebra is bounded uniformly in the field and the action, in each
fixed dimension. The bound also applies in positive characteristic. -/
theorem finrank_le_integralOrderIsogenyMultiplier {O : Type v} [Ring O]
    [Module.Finite ℤ O] (b : O) {K : Type u} [Field K] [IsAlgClosed K]
    (A : AbelianScheme (Spec (CommRingCat.of K))) {g : ℕ}
    (hg : A.HasRelativeDimension g) (H : LineBundle A.X.left) (hH : H.IsAmple)
    (ρ : O →+* End A) (hb : IsIsogeny (ρ b).asHom) (x : A.X.left) :
    (hom (ρ b).asHom).finrank x ≤ integralOrderIsogenyMultiplier b ^ (2 * g) := by
  let n := integralOrderIsogenyMultiplier b
  have hn : 0 < n := integralOrderIsogenyMultiplier_pos b
  obtain ⟨c, hc⟩ := integralOrderIsogenyMultiplier_factor b
  have hfactor : ρ c * ρ b = ((n : ℤ) : End A) := hc ρ fun f g hfg =>
    CategoryTheory.End.ext (IsogenyActionDescent.hom_ext hb _ _
      (congrArg CategoryTheory.End.asHom hfg))
  let d : End A := ρ c
  have hcomp : (ρ b).asHom ≫ d.asHom = multiplication A (n : ℤ) := by
    rw [← zsmul_one] at hfactor
    exact congrArg (fun z : End A => z.asHom) hfactor
  obtain ⟨hmul, hrank⟩ := multiplication_isIsogeny_finrank_of_symmetricMultiplication
    (GroupScheme.fieldSymmetricMultiplicationPullbackOfCube GroupScheme.fieldCubePullback)
    A g hg H hH n hn
  have hsurj : Surjective (hom (ρ b).asHom ≫ hom d.asHom) := by
    rw [← hom_comp, hcomp, hom_multiplication]
    exact hmul.2.2
  have hd : IsIsogeny d.asHom :=
    fieldSurjectiveEndomorphismIsogeny K A _ (Surjective.of_comp (hom (ρ b).asHom) (hom d.asHom))
  have hdpos : 1 ≤ (hom d.asHom).finrank x := by
    obtain ⟨hfin, hflat, hdSurj⟩ := (isIsogeny_iff d.asHom).mp hd
    have := locallyOfFinitePresentation_of_isFinite A (hom d.asHom)
    exact ((Scheme.Hom.one_le_finrank_iff_surjective (hom d.asHom)).mpr hdSurj) x
  calc
    (hom (ρ b).asHom).finrank x ≤ (hom (ρ b).asHom).finrank x * (hom d.asHom).finrank x := by
      simpa only [mul_one] using Nat.mul_le_mul_left ((hom (ρ b).asHom).finrank x) hdpos
    _ = n ^ (2 * g) := by
      rw [← finrank_comp_of_isIsogeny _ _ hb hd _ (fun y => finrank_eq_of_isIsogeny _ hb y x) x x,
        hcomp, hom_multiplication]
      exact hrank x

#print axioms exists_mul_sub_int_annihilated
#print axioms integralOrderIsogenyMultiplier_pos
#print axioms integralOrderIsogenyMultiplier_factor
#print axioms finrank_le_integralOrderIsogenyMultiplier

end Langlands.AbelianScheme
