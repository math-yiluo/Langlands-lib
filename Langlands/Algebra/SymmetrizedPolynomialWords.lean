import Langlands.Algebra.SymmetricAlgebraEnvelopingSymmetrization
import Langlands.Representation.Archimedean.Kostant.OrderedMonomials
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # Symmetrized polynomial words -/

noncomputable section

open Langlands.Archimedean.Kostant

set_option autoImplicit false

namespace Langlands.Algebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

private def averagedWord (l : List (Fin n)) : MonoidAlgebra ℂ (FreeMonoid (Fin n)) :=
  (Fintype.card (Equiv.Perm (Fin l.length)) : ℂ)⁻¹ •
    ∑ σ : Equiv.Perm (Fin l.length),
      MonoidAlgebra.single (FreeMonoid.ofList (List.ofFn (l.get ∘ σ))) 1

private theorem averagedWord_coeff_eq_zero (l : List (Fin n)) {w : FreeMonoid (Fin n)}
    (hw : w.length ≠ l.length) : (averagedWord l).coeff w = 0 := by
  classical
  rw [averagedWord, MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_zero, smul_zero]
  intro σ _
  rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne]
  intro h
  apply hw
  rw [h]
  simp [FreeMonoid.length]

local notation "indices" => List.finRange n

private theorem indices_nodup : (indices).Nodup := List.nodup_finRange n

private theorem mem_indices (i : Fin n) : i ∈ indices := List.mem_finRange i

private theorem expanded_X_prod (a : Fin n →₀ ℕ) :
    ((expand indices a).map (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℝ)).prod =
      MvPolynomial.monomial a 1 := by
  rw [list_prod_map_X, coe_expand indices_nodup mem_indices, Finsupp.toMultiset_toFinsupp]

/-- Replace each real monomial by the average of all orderings of its variables. -/
def symmetrizedPolynomialWords (p : MvPolynomial (Fin n) ℝ) :
    MonoidAlgebra ℂ (FreeMonoid (Fin n)) :=
  ∑ a ∈ p.support, (p.coeff a : ℂ) • averagedWord (expand indices a)

/-- A homogeneous polynomial lifts to words whose length is its degree. -/
theorem length_of_mem_symmetrizedPolynomialWords_support {p : MvPolynomial (Fin n) ℝ}
    {d : ℕ} (hp : p.IsHomogeneous d) {w : FreeMonoid (Fin n)}
    (hw : w ∈ (symmetrizedPolynomialWords p).coeff.support) : w.length = d := by
  classical
  by_contra hwd
  apply (Finsupp.mem_support_iff.mp hw)
  rw [symmetrizedPolynomialWords, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro a ha
  have had : a.degree = d := by
    by_contra hd
    exact (MvPolynomial.mem_support_iff.mp ha) (hp.coeff_eq_zero hd)
  rw [MonoidAlgebra.coeff_smul_apply, averagedWord_coeff_eq_zero, smul_zero]
  rw [length_expand indices_nodup mem_indices, had]
  exact hwd

/-- Evaluate a word by replacing each letter by its real scalar value. -/
def wordSymbolEvaluation (v : Fin n → ℝ) :
    MonoidAlgebra ℂ (FreeMonoid (Fin n)) →ₐ[ℂ] ℂ :=
  MonoidAlgebra.lift ℂ ℂ _ (FreeMonoid.lift fun i ↦ (v i : ℂ))

private theorem wordSymbolEvaluation_averagedWord (v : Fin n → ℝ) (l : List (Fin n)) :
    wordSymbolEvaluation v (averagedWord l) = (l.map fun i ↦ (v i : ℂ)).prod := by
  simp only [wordSymbolEvaluation, averagedWord, map_smul, map_sum, MonoidAlgebra.lift_single,
    one_smul, FreeMonoid.lift_ofList, List.map_ofFn, List.prod_ofFn]
  have h (σ : Equiv.Perm (Fin l.length)) :
      ∏ j, (v (l.get (σ j)) : ℂ) = (l.map fun i ↦ (v i : ℂ)).prod := by
    rw [Equiv.prod_comp σ (fun j ↦ (v (l.get j) : ℂ))]
    conv_rhs => rw [← List.ofFn_get l, List.map_ofFn, List.prod_ofFn]
    rfl
  simp only [Function.comp_apply, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

/-- Commutative evaluation recovers the original polynomial. -/
theorem wordSymbolEvaluation_symmetrizedPolynomialWords
    (v : Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ) :
    wordSymbolEvaluation v (symmetrizedPolynomialWords p) = (MvPolynomial.eval v p : ℂ) := by
  classical
  conv_rhs => rw [p.as_sum]
  simp only [symmetrizedPolynomialWords, map_sum, map_smul, wordSymbolEvaluation_averagedWord,
    Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← show MvPolynomial.C (p.coeff a) * MvPolynomial.monomial a 1 =
      MvPolynomial.monomial a (p.coeff a) by
    rw [MvPolynomial.C_mul_monomial, mul_one]]
  rw [map_mul, MvPolynomial.eval_C, Complex.ofReal_mul, ← expanded_X_prod a]
  simp only [map_list_prod, List.map_map, Function.comp_def, MvPolynomial.eval_X, smul_eq_mul]
  congr 1
  simpa only [List.map_map, Function.comp_def, Complex.ofRealHom_eq_coe] using
    (map_list_prod Complex.ofRealHom ((expand indices a).map v)).symm

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "S" => SymmetricAlgebra ℂ L

private theorem lift_averagedWord (s : Fin n → L) (l : List (Fin n)) :
    MonoidAlgebra.lift ℂ U _ (FreeMonoid.lift fun i ↦ UniversalEnvelopingAlgebra.ι ℂ (s i))
        (averagedWord l) =
      UniversalEnveloping.symmetricAlgebraSymmetrize ℂ L
        ((l.map fun i ↦ SymmetricAlgebra.ι ℂ L (s i)).prod) := by
  have h : ((l.map fun i ↦ SymmetricAlgebra.ι ℂ L (s i)).prod) =
      (((l.map s).map (SymmetricAlgebra.ι ℂ L)).prod) := by rw [List.map_map]; rfl
  rw [h, UniversalEnveloping.symmetricAlgebraSymmetrize_prod]
  simp only [averagedWord, map_smul, map_sum, MonoidAlgebra.lift_single, one_smul,
    FreeMonoid.lift_ofList, UniversalEnveloping.symmetricWord_apply,
    UniversalEnveloping.orderedWord_apply, UniversalEnveloping.word, List.map_ofFn]
  let e := (finCongr (List.length_map (f := s) (as := l)).symm).permCongr
  have hcard := Fintype.card_congr e
  rw [hcard]
  congr 1
  apply Fintype.sum_equiv e
  intro σ
  congr 1
  apply List.ext_getElem (by simp)
  intro j _ _
  simp [e, Function.comp_def, finCongr_apply, List.get_eq_getElem]

/-- Evaluating the words in the enveloping algebra gives normalized symmetrization. -/
theorem lift_symmetrizedPolynomialWords (s : Fin n → L) (p : MvPolynomial (Fin n) ℝ) :
    MonoidAlgebra.lift ℂ U _ (FreeMonoid.lift fun i ↦ UniversalEnvelopingAlgebra.ι ℂ (s i))
        (symmetrizedPolynomialWords p) =
      UniversalEnveloping.symmetricAlgebraSymmetrize ℂ L
        (MvPolynomial.aeval (fun i ↦ SymmetricAlgebra.ι ℂ L (s i)) p) := by
  classical
  conv_rhs => rw [p.as_sum]
  simp only [symmetrizedPolynomialWords, map_sum, map_smul, lift_averagedWord]
  apply Finset.sum_congr rfl
  intro a _
  rw [← show MvPolynomial.C (p.coeff a) * MvPolynomial.monomial a 1 =
      MvPolynomial.monomial a (p.coeff a) by
    rw [MvPolynomial.C_mul_monomial, mul_one]]
  rw [map_mul, MvPolynomial.aeval_C,
    IsScalarTower.algebraMap_apply ℝ ℂ S, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, map_smul, ← expanded_X_prod a]
  simp [map_list_prod, List.map_map, Function.comp_def]

end Langlands.Algebra
