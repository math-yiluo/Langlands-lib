import Langlands.Global.AdelicGroupLocalPoints
import Langlands.GroupScheme.Lie.Adjoint
import Langlands.GroupScheme.Lie.FiniteDimensional
import Langlands.GroupScheme.Rational.Characters
import Langlands.GroupScheme.Reductive.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree

/-! # Arthur's generalized Weyl discriminant and admissibility -/

noncomputable section

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Global Polynomial

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

section Lie

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}

/-- The polynomial det((1 + X)I − Ad(g)) on the actual Lie algebra. -/
def weylPolynomial (hG : IsConnectedReductive G) (g : rationalPoints G) : Polynomial k :=
  letI := hG.isAffineHom
  letI := hG.smooth
  let a : Module.End k (Additive (lieKernel G k)) := adjoint G k (toUnit _ ≫ g)
  LinearMap.charpoly (a - (1 : Module.End k (Additive (lieKernel G k))))

/-- The lowest nonvanishing coefficient of the shifted characteristic polynomial. -/
def weylDiscriminant (hG : IsConnectedReductive G) (g : rationalPoints G) : k :=
  (weylPolynomial hG g).trailingCoeff

theorem weylPolynomial_monic (hG : IsConnectedReductive G) (g : rationalPoints G) :
    (weylPolynomial hG g).Monic := by
  let _ := hG.isAffineHom
  let _ := hG.smooth
  unfold weylPolynomial
  exact LinearMap.charpoly_monic _

theorem weylDiscriminant_ne_zero (hG : IsConnectedReductive G) (g : rationalPoints G) :
    weylDiscriminant hG g ≠ 0 :=
  trailingCoeff_nonzero_iff_nonzero.mpr (weylPolynomial_monic hG g).ne_zero

private theorem charpoly_sub_one_conj {H V : Type*} [Group H] [AddCommGroup V]
    [Module k V] [Module.Finite k V] (f : H →* Module.End k V) (x g : H) :
    LinearMap.charpoly (f (x * g * x⁻¹) - 1) = LinearMap.charpoly (f g - 1) := by
  let e := LinearMap.GeneralLinearGroup.toLinearEquiv (f.toHomUnits x)
  rw [← e.charpoly_conj (f g - 1)]
  congr 1
  ext v
  rw [map_mul, map_mul, LinearMap.sub_apply, LinearEquiv.conj_apply_apply,
    LinearMap.sub_apply, map_sub, Module.End.one_apply, Module.End.one_apply,
    LinearEquiv.apply_symm_apply]
  rfl

theorem weylPolynomial_conj (hG : IsConnectedReductive G) (x g : rationalPoints G) :
    weylPolynomial hG (x * g * x⁻¹) = weylPolynomial hG g := by
  let _ := hG.isAffineHom
  let _ := hG.smooth
  unfold weylPolynomial
  simp only [MonObj.comp_mul, GrpObj.comp_inv]
  exact charpoly_sub_one_conj (adjoint G k) (toUnit _ ≫ x) (toUnit _ ≫ g)

theorem weylDiscriminant_conj (hG : IsConnectedReductive G) (x g : rationalPoints G) :
    weylDiscriminant hG (x * g * x⁻¹) = weylDiscriminant hG g := by
  rw [weylDiscriminant, weylPolynomial_conj, weylDiscriminant]

end Lie

variable (F : Type u) [Field F] [NumberField F] (S : Finset (Place F))

/-- A coefficient vector at each place in `S`, encoded as a polynomial. -/
abbrev PolynomialTuple := (v : S) → Polynomial (placeCompletion F v.val)

/-- Coefficientwise localization of a global polynomial. -/
def localizePolynomial (p : Polynomial F) : PolynomialTuple F S :=
  fun v => p.map (algebraMap F (placeCompletion F v.val))

/-- Every coefficient is integral away from `S`. -/
def IntegralOutside (p : Polynomial F) : Prop :=
  ∀ v : FinitePlace F, Sum.inr v ∉ S → ∀ n : ℕ, v.valuation F (p.coeff n) ≤ 1

/-- The given scalar is a unit at every finite place outside `S`. -/
def UnitOutside (a : F) : Prop :=
  ∀ v : FinitePlace F, Sum.inr v ∉ S → v.valuation F a = 1

/-- Admissibility in the coefficient space. Every global polynomial in the
specified intersection is tested, whether or not it comes from a group point. -/
def Admissible (C : Set (PolynomialTuple F S)) : Prop :=
  (∀ w : InfinitePlace F, Sum.inl w ∈ S) ∧ 0 ∉ C ∧
  ∀ p : Polynomial F, localizePolynomial F S p ∈ C → IntegralOutside F S p →
    UnitOutside F S p.trailingCoeff

/-- Admissibility of a set of adelic coefficient vectors for the given `S`. -/
def AdelicAdmissible (C : Set ((v : Place F) → Polynomial (placeCompletion F v))) : Prop :=
  ∃ D : Set (PolynomialTuple F S), Admissible F S D ∧ ∀ x ∈ C,
    (fun v : S => x v.val) ∈ D ∧ ∀ v : FinitePlace F, Sum.inr v ∉ S →
      ∀ n : ℕ, (x (.inr v)).coeff n ∈ v.adicCompletionIntegers F

theorem localizePolynomial_injective (hS : S.Nonempty) :
    Function.Injective (localizePolynomial F S) := by
  obtain ⟨v, hv⟩ := hS
  have : Nontrivial (placeCompletion F v) := by
    cases v with
    | inl w => exact inferInstanceAs (Nontrivial w.Completion)
    | inr v => exact inferInstanceAs (Nontrivial (v.adicCompletion F))
  intro p q h
  exact Polynomial.map_injective _ (algebraMap F (placeCompletion F v)).injective
    (congrFun h ⟨v, hv⟩)

theorem admissible_singleton_iff (p : Polynomial F) :
    Admissible F S {localizePolynomial F S p} ↔
      (∀ w : InfinitePlace F, Sum.inl w ∈ S) ∧ p ≠ 0 ∧
        (IntegralOutside F S p → UnitOutside F S p.trailingCoeff) := by
  have hzero : localizePolynomial F S 0 = 0 := by
    funext v
    exact Polynomial.map_zero (algebraMap F (placeCompletion F v.val))
  constructor
  · rintro ⟨hinf, hn, h⟩
    refine ⟨hinf, ?_, h p rfl⟩
    rintro rfl
    exact hn hzero.symm
  · rintro ⟨hinf, hn, h⟩
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have inj := localizePolynomial_injective F S ⟨_, hinf w⟩
    refine ⟨hinf, fun he => hn (inj (Eq.trans (Eq.symm he) hzero.symm)), ?_⟩
    intro q hq
    rw [inj (show localizePolynomial F S q = _ from hq)]
    exact h

/-- The coefficient tuple of a global polynomial at all places. -/
def diagonalPolynomial (p : Polynomial F) (v : Place F) : Polynomial (placeCompletion F v) :=
  p.map (algebraMap F (placeCompletion F v))

open IsDedekindDomain.HeightOneSpectrum in
theorem diagonalPolynomial_integral_iff (p : Polynomial F) (v : FinitePlace F) (n : ℕ) :
    (diagonalPolynomial F p (.inr v)).coeff n ∈ v.adicCompletionIntegers F ↔
      v.valuation F (p.coeff n) ≤ 1 := by
  rw [diagonalPolynomial, Polynomial.coeff_map]
  change (↑(p.coeff n) : v.adicCompletion F) ∈ v.adicCompletionIntegers F ↔ _
  rw [mem_adicCompletionIntegers, valuedAdicCompletion_eq_valuation']

theorem adelicAdmissible_diagonal_iff (p : Polynomial F) :
    AdelicAdmissible F S {diagonalPolynomial F p} ↔
      (∀ w : InfinitePlace F, Sum.inl w ∈ S) ∧ p ≠ 0 ∧
        IntegralOutside F S p ∧ UnitOutside F S p.trailingCoeff := by
  constructor
  · rintro ⟨D, ⟨hinf, hn, h⟩, hd⟩
    obtain ⟨hp, hcoeff⟩ := hd _ rfl
    have hi : IntegralOutside F S p := fun v hv n =>
      (diagonalPolynomial_integral_iff F p v n).mp (hcoeff v hv n)
    refine ⟨hinf, ?_, hi, h p hp hi⟩
    rintro rfl
    apply hn
    convert hp using 1
    funext v
    exact (Polynomial.map_zero (algebraMap F (placeCompletion F v.val))).symm
  · rintro ⟨hinf, hn, hi, hu⟩
    refine ⟨{localizePolynomial F S p}, (admissible_singleton_iff F S p).mpr
      ⟨hinf, hn, fun _ => hu⟩, ?_⟩
    rintro _ rfl
    exact ⟨rfl, fun v hv n => (diagonalPolynomial_integral_iff F p v n).mpr (hi v hv n)⟩

end Langlands.Stabilization.Geometric
