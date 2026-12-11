import Langlands.Algebra.HarishChandra.CartanVermaTrace
import Langlands.Algebra.HahnGeometricWord

/-!
# Cartan word polynomials for the graded Verma trace

A Cartan word has a polynomial expression in the positive-degree negative-root
monomials and their geometric sums.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Langlands.Algebra.HarishChandra.SortedWeightBasis

open Langlands.Algebra.UniversalEnveloping

noncomputable section

universe u

variable {L : Type u} [LieRing L] [LieAlgebra ℂ L]
variable {H : LieSubalgebra ℂ L} {X : H} (B : SortedWeightBasis H X)

local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

/-- The basis letters of negative real weight. -/
abbrev NegativeLetterIndex := {i : Fin B.n // realWeight B.w X i < 0}

private theorem exponent_zero_of_not_negative (e : B.NegativeExponents) (i : Fin B.n)
    (hi : ¬ realWeight B.w X i < 0) : e.1 i = 0 :=
  not_not.mp (mt (e.2 i) hi)

private def exponentEquiv : B.NegativeExponents ≃ (B.NegativeLetterIndex → ℕ) where
  toFun e i := e.1 i
  invFun e := by
    classical
    refine ⟨fun i => if hi : realWeight B.w X i < 0 then e ⟨i, hi⟩ else 0, ?_⟩
    intro i hi
    by_contra hn
    exact hi (dite_eq_right hn)
  left_inv e := by
    classical
    apply Subtype.ext
    funext i
    by_cases hi : realWeight B.w X i < 0
    · exact dite_eq_left hi
    · exact (dite_eq_right hi).trans (B.exponent_zero_of_not_negative e i hi).symm
  right_inv e := by
    classical
    funext i
    exact dite_eq_left i.2

private theorem sum_negativeLetters {A : Type*} [AddCommMonoid A] (f : Fin B.n → A)
    (hf : ∀ i, ¬ realWeight B.w X i < 0 → f i = 0) :
    (∑ i : B.NegativeLetterIndex, f i) = ∑ i, f i := by
  classical
  have h := Fintype.sum_subtype_add_sum_subtype (fun i => realWeight B.w X i < 0) f
  rwa [show (∑ i : {i : Fin B.n // ¬ realWeight B.w X i < 0}, f i) = 0 from
    Finset.sum_eq_zero (fun i _ => hf i i.2), add_zero] at h

private theorem highestWeightVermaDegree_eq_negativeSum (e : B.NegativeExponents) :
    B.highestWeightVermaDegree e =
      ∑ i : B.NegativeLetterIndex, (B.exponentEquiv e i : ℝ) * (-realWeight B.w X i) := by
  rw [highestWeightVermaDegree_eq_sum]
  symm
  refine B.sum_negativeLetters (fun i => (e.1 i : ℝ) * (-realWeight B.w X i)) ?_
  intro i hi
  simp [B.exponent_zero_of_not_negative e i hi]

private theorem monomialRootWeight_eq_negativeSum (e : B.NegativeExponents) (h : H) :
    monomialRootWeight B.w e.1 h =
      ∑ i : B.NegativeLetterIndex, (B.exponentEquiv e i : ℂ) * B.w i h := by
  rw [monomialRootWeight]
  symm
  refine B.sum_negativeLetters (fun i => (e.1 i : ℂ) * B.w i h) ?_
  intro i hi
  simp [B.exponent_zero_of_not_negative e i hi]

private theorem highestWeightVermaMultiplier_eq_negativeProd (a : Fin B.n → ℂ)
    (e : B.NegativeExponents) : B.highestWeightVermaMultiplier a e =
      ∏ i : B.NegativeLetterIndex, a i ^ B.exponentEquiv e i := by
  classical
  have h := Fintype.prod_subtype_mul_prod_subtype (fun i => realWeight B.w X i < 0)
    (fun i => a i ^ e.1 i)
  rw [show (∏ i : {i : Fin B.n // ¬ realWeight B.w X i < 0}, a i ^ e.1 i) = 1 from
    Finset.prod_eq_one (fun i _ => by simp [B.exponent_zero_of_not_negative e i i.2]), mul_one] at h
  exact h.symm

/-- The polynomial for a Cartan word in the negative-root variables and their
geometric sums, at highest weight `ν`. -/
def highestWeightVermaWordPolynomial (ν : H →ₗ[ℂ] ℂ) (w : List H) :
    MvPolynomial (B.NegativeLetterIndex ⊕ B.NegativeLetterIndex) ℂ :=
  geometricWord ν (fun h i => B.w i h) w

/-- The graded trace on a Cartan word is the Hahn evaluation of its word polynomial. -/
theorem highestWeightVermaTrace_cartanWord (hab : IsLieAbelian H) (ν : H →ₗ[ℂ] ℂ)
    (a : Fin B.n → ℂ) (w : List H) :
    B.highestWeightVermaTrace hab ν a (w.map (fun h : H => ι (h : L))).prod =
      MvPolynomial.aeval (Sum.elim
        (fun i : B.NegativeLetterIndex => HahnSeries.single (-realWeight B.w X i) (a i))
        (fun i : B.NegativeLetterIndex => (HahnSeries.SummableFamily.powers
          (HahnSeries.single (-realWeight B.w X i) (a i))).hsum))
        (B.highestWeightVermaWordPolynomial ν w) := by
  classical
  ext r
  let E := B.exponentEquiv
  let t₀ := degreeFiber B.highestWeightVermaDegree B.highestWeightVermaDegree_finite r
  let t := t₀.map E.toEmbedding
  have ht (e : B.NegativeLetterIndex → ℕ) :
      e ∈ t ↔ (∑ i : B.NegativeLetterIndex, (e i : ℝ) * (-realWeight B.w X i)) = r := by
    obtain ⟨f, rfl⟩ := E.surjective e
    change E.toEmbedding f ∈ t₀.map E.toEmbedding ↔ _
    rw [Finset.mem_map, ← B.highestWeightVermaDegree_eq_negativeSum f]
    constructor
    · rintro ⟨g, hg, hgf⟩
      exact (mem_degreeFiber _ _ _ _).mp (E.injective hgf ▸ hg)
    · intro hf
      exact ⟨f, (mem_degreeFiber _ _ _ _).mpr hf, rfl⟩
  rw [B.highestWeightVermaTrace_coeff_cartanWord, highestWeightVermaWordPolynomial,
    coeff_aeval_hahnGeometricWord _ (fun i : B.NegativeLetterIndex => neg_pos.mpr i.2)
      (fun i => a i) ν (fun h i => B.w i h) w r t ht]
  change ∑ e ∈ t₀, _ = ∑ e ∈ t₀.map E.toEmbedding, _
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [B.highestWeightVermaMultiplier_eq_negativeProd, mul_comm]
  congr 1
  simp only [B.monomialRootWeight_eq_negativeSum]
  rfl

end

end Langlands.Algebra.HarishChandra.SortedWeightBasis
