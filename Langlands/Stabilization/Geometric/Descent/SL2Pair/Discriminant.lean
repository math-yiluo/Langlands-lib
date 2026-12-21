import Langlands.Stabilization.Geometric.Descent.SL2Pair.Jordan
import Langlands.Stabilization.Geometric.Admissibility
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! # Discriminant and admissible places for the quarter turn -/

noncomputable section

open Langlands.GroupScheme Langlands.Global Polynomial

universe u

namespace Langlands.Stabilization.Geometric.Descent.SL2Pair

/-- The polynomial predicted by the four fixed directions and two negative
    directions of the adjoint action of the quarter turn. -/
def rotationPolynomial (R : Type u) [CommRing R] : R[X] := X ^ 4 * (X + 2) ^ 2

section Arithmetic

variable (F : Type u) [Field F] [NumberField F]

local notation "O" => NumberField.RingOfIntegers F

theorem rotationPolynomial_trailing : (rotationPolynomial F).trailingCoeff = 4 := by
  have h : ((X + 2 : F[X]) ^ 2).coeff 0 = 4 := by
    rw [coeff_zero_eq_eval_zero]
    norm_num
  have hn : ((X + 2 : F[X]) ^ 2).coeff 0 ≠ 0 := h.trans_ne (by norm_num)
  have hp : (X + 2 : F[X]) ^ 2 ≠ 0 := fun e => hn (by rw [e, coeff_zero])
  rw [rotationPolynomial, mul_comm, trailingCoeff, natTrailingDegree_mul_X_pow hp,
    coeff_mul_X_pow, natTrailingDegree_eq_zero.mpr (.inr hn), h]

theorem rotationPolynomial_ne_zero : rotationPolynomial F ≠ 0 :=
  trailingCoeff_nonzero_iff_nonzero.mp ((rotationPolynomial_trailing F).trans_ne (by norm_num))

theorem rotationPolynomial_integral (S : Finset (Place F)) :
    IntegralOutside F S (rotationPolynomial F) := by
  have hmap : (rotationPolynomial O).map (algebraMap O F) = rotationPolynomial F := by
    simp [rotationPolynomial]
  intro v _ n
  rw [← hmap, coeff_map]
  exact v.valuation_le_one _

theorem finite_dyadic : {v : FinitePlace F | (2 : O) ∈ v.asIdeal}.Finite := by
  have h : Ideal.span {(2 : O)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    norm_num
  exact (Ideal.finite_factors h).subset fun _ hv => Ideal.dvd_span_singleton.mpr hv

/-- The archimedean places together with the primes above two. -/
def essentialPlaces : Finset (Place F) := by
  classical
  exact (Finset.univ : Finset (InfinitePlace F)).image Sum.inl ∪
    (finite_dyadic F).toFinset.image Sum.inr

@[simp] theorem infinite_mem_essentialPlaces (w : InfinitePlace F) :
    Sum.inl w ∈ essentialPlaces F := by
  classical
  simp [essentialPlaces]

@[simp] theorem finite_mem_essentialPlaces (v : FinitePlace F) :
    Sum.inr v ∈ essentialPlaces F ↔ (2 : O) ∈ v.asIdeal := by
  classical
  simp [essentialPlaces]

theorem valuation_four_eq_one_iff (v : FinitePlace F) :
    v.valuation F 4 = 1 ↔ (2 : O) ∉ v.asIdeal := by
  have he : algebraMap O F ((2 : O) ^ 2) = 4 := by
    rw [map_pow, map_ofNat]
    norm_num
  rw [← he, v.valuation_eq_one_iff_notMem]
  exact not_congr (v.isPrime.pow_mem_iff_mem 2 (by decide))

variable (S : Finset (Place F))

theorem essentialPlaces_subset_iff : essentialPlaces F ⊆ S ↔
    (∀ w : InfinitePlace F, Sum.inl w ∈ S) ∧ UnitOutside F S 4 := by
  constructor
  · intro hs
    exact ⟨fun w => hs (infinite_mem_essentialPlaces F w), fun v hv =>
      (valuation_four_eq_one_iff F v).mpr fun h => hv (hs ((finite_mem_essentialPlaces F v).mpr h))⟩
  · rintro ⟨hi, hu⟩ (w | v) h
    · exact hi w
    · by_contra hv
      exact (valuation_four_eq_one_iff F v).mp (hu v hv) ((finite_mem_essentialPlaces F v).mp h)

theorem rotationPolynomial_admissible_iff :
    Admissible F S {localizePolynomial F S (rotationPolynomial F)} ↔ essentialPlaces F ⊆ S := by
  rw [admissible_singleton_iff, essentialPlaces_subset_iff, rotationPolynomial_trailing]
  exact and_congr_right fun _ => ⟨fun h => h.2 (rotationPolynomial_integral F S),
    fun h => ⟨rotationPolynomial_ne_zero F, fun _ => h⟩⟩

theorem rotationPolynomial_adelicAdmissible_iff :
    AdelicAdmissible F S {diagonalPolynomial F (rotationPolynomial F)} ↔ essentialPlaces F ⊆ S := by
  rw [adelicAdmissible_diagonal_iff, essentialPlaces_subset_iff, rotationPolynomial_trailing]
  exact and_congr_right fun _ => ⟨fun h => h.2.2,
    fun h => ⟨rotationPolynomial_ne_zero F, rotationPolynomial_integral F S, h⟩⟩

end Arithmetic

/-- The shifted adjoint characteristic polynomial, its first nonzero coefficient,
    and the exact place conditions on the rational semisimple part. -/
def DiscriminantStatement : Prop :=
  ∀ hG : IsConnectedReductive (group ℚ),
    weylPolynomial hG (c ℚ) = rotationPolynomial ℚ ∧
    weylDiscriminant hG (c ℚ) = 4 ∧
    ∀ S : Finset (Place ℚ),
      (Admissible ℚ S {localizePolynomial ℚ S (weylPolynomial hG (c ℚ))} ↔ essentialPlaces ℚ ⊆ S) ∧
      (AdelicAdmissible ℚ S {diagonalPolynomial ℚ (weylPolynomial hG (c ℚ))} ↔
        essentialPlaces ℚ ⊆ S)

end Langlands.Stabilization.Geometric.Descent.SL2Pair
