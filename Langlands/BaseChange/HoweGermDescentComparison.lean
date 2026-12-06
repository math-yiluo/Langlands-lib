import Langlands.BaseChange.HoweGermPolynomialPairing
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Finsupp.Multiset
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Coefficient comparison in the germ descent -/

noncomputable section

namespace Langlands.BaseChange

open MvPolynomial

variable {σ R : Type*} [Fintype σ] [CommRing R]

private def partitionPartIndices {n : ℕ} (part : n.Partition) : Multiset (Fin n) :=
  part.parts.attach.map fun k =>
    ⟨k.val - 1, lt_of_lt_of_le (Nat.sub_lt (part.parts_pos k.property) (by decide : 0 < 1))
      (Nat.Partition.le_of_mem_parts k.property)⟩

private theorem partitionPartIndices_map {n : ℕ} (part : n.Partition) :
    (partitionPartIndices part).map (fun i : Fin n => (i : ℕ) + 1) = part.parts := by
  calc
    _ = part.parts.attach.map Subtype.val := by
      rw [partitionPartIndices, Multiset.map_map]
      apply congrArg (fun f => part.parts.attach.map f)
      funext i
      exact Nat.sub_add_cancel (part.parts_pos i.property)
    _ = _ := Multiset.attach_map_val _

private theorem partitionPartIndices_injective (n : ℕ) :
    Function.Injective (partitionPartIndices (n := n)) := by
  intro part other h
  apply Nat.Partition.ext
  simpa only [partitionPartIndices_map] using
    congrArg (fun parts : Multiset (Fin n) => parts.map (fun i : Fin n => (i : ℕ) + 1)) h

private theorem esymmAlgHom_partitionMonomial {n : ℕ} (part : n.Partition) (a : R) :
    (esymmAlgHom σ R n (monomial (partitionPartIndices part).toFinsupp a)).val =
      C a * esymmPart σ R part := by
  rw [esymmAlgHom_apply, aeval_monomial, algebraMap_eq, esymmPart,
    ← partitionPartIndices_map part]
  simp only [Finsupp.prod, Multiset.toFinsupp_support, Multiset.toFinsupp_apply, Multiset.map_map,
    Finset.prod_multiset_map_count, Function.comp_apply]

private def partitionCoefficientPolynomial {n : ℕ} (germs : n.Partition → R) :
    MvPolynomial (Fin n) R :=
  ∑ part, monomial (partitionPartIndices part).toFinsupp (germs part)

private theorem coeff_partitionCoefficientPolynomial {n : ℕ} (germs : n.Partition → R)
    (part : n.Partition) :
    (partitionCoefficientPolynomial germs).coeff (partitionPartIndices part).toFinsupp =
      germs part := by
  classical
  have hinj := Multiset.toFinsupp.injective.comp (partitionPartIndices_injective n)
  simp only [partitionCoefficientPolynomial, coeff_sum, coeff_monomial,
    ← Function.comp_apply (f := Multiset.toFinsupp) (g := partitionPartIndices),
    hinj.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem esymmAlgHom_partitionCoefficientPolynomial {n : ℕ} (germs : n.Partition → R) :
    (esymmAlgHom σ R n (partitionCoefficientPolynomial germs)).val =
      howeGermPolynomial germs := by
  simp only [partitionCoefficientPolynomial, howeGermPolynomial, map_sum,
    AddSubmonoidClass.coe_finsetSum, esymmAlgHom_partitionMonomial]

/-- In at least as many variables as the degree, the elementary symmetric products
retain all the partition coefficients. -/
theorem howeGermPolynomial_injective {n : ℕ} (hn : n ≤ Fintype.card σ) :
    Function.Injective (howeGermPolynomial (σ := σ) (R := R) (n := n)) := by
  intro germs other h
  have hp := esymmAlgHom_injective R hn (Subtype.ext (show
    (esymmAlgHom σ R n (partitionCoefficientPolynomial germs)).val =
      (esymmAlgHom σ R n (partitionCoefficientPolynomial other)).val by
    simpa only [esymmAlgHom_partitionCoefficientPolynomial] using h))
  funext part
  simpa only [coeff_partitionCoefficientPolynomial] using
    congrArg (fun P : MvPolynomial (Fin n) R => P.coeff (partitionPartIndices part).toFinsupp) hp

private theorem howeGermPolynomial_smul {n : ℕ} (c : R) (germs : n.Partition → R) :
    c • howeGermPolynomial (σ := σ) germs = howeGermPolynomial (fun part => c * germs part) := by
  simp only [smul_eq_C_mul, howeGermPolynomial, Finset.mul_sum, map_mul, mul_assoc]

/-- Waldspurger VIII 1 (i) at the level of the two Adams recurrences.
The determinant orders are `d` over the scalar subfield and `a` on the upper
extension side. The sign of the transfer-factor change is the quotient of
the two signs in the recurrences. -/
def HoweGermDescentComparisonStatement : Prop :=
  ∀ (N n n' m r f : ℕ) (d a : ℤ), n ≤ N →
  ∀ (upperG upperH : n.Partition → ℂ) (lowerG lowerH : n'.Partition → ℂ) (Δ Δ' : ℂ),
    Δ = (-1 : ℂ) ^ (((r : ℤ) - 1) * (m : ℤ) * d) * Δ' →
    (∀ part, Δ' * lowerG part = lowerH part) →
    let sG : ℂ := (-1 : ℂ) ^ ((r : ℤ) * (m : ℤ) * d - a)
    let sH : ℂ := (-1 : ℂ) ^ ((m : ℤ) * d - a)
    sG • howeGermPolynomial (σ := Fin N) upperG = expand f (howeGermPolynomial lowerG) →
    sH • howeGermPolynomial (σ := Fin N) upperH = expand f (howeGermPolynomial lowerH) →
    ∀ part, Δ * upperG part = upperH part

/-- Move the lower factor through the Adams substitution and compare the
coefficients in the elementary basis. -/
theorem howeGermDescentComparison : HoweGermDescentComparisonStatement := by
  intro N n n' m r f d a hn upperG upperH lowerG lowerH Δ Δ' hΔ hLower sG sH hG hH
  let s : ℂ := (-1 : ℂ) ^ (((r : ℤ) - 1) * (m : ℤ) * d)
  have hsign : sH * s = sG := by
    dsimp only [s, sH, sG]
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    congr 1
    ring
  have hLowerPoly : Δ' • howeGermPolynomial (σ := Fin N) lowerG = howeGermPolynomial lowerH := by
    rw [howeGermPolynomial_smul, funext hLower]
  have hPoly : sH • (Δ • howeGermPolynomial (σ := Fin N) upperG) =
      sH • howeGermPolynomial upperH := calc
    _ = Δ' • (sG • howeGermPolynomial upperG) := by
      rw [smul_smul, smul_smul, hΔ, ← hsign, ← mul_assoc, mul_comm (sH * s)]
    _ = Δ' • expand f (howeGermPolynomial lowerG) := by rw [hG]
    _ = expand f (Δ' • howeGermPolynomial lowerG) :=
      ((expand f).toLinearMap.map_smul Δ' (howeGermPolynomial lowerG)).symm
    _ = _ := by rw [hLowerPoly, hH]
  simp only [howeGermPolynomial_smul] at hPoly
  have hCoeffs := howeGermPolynomial_injective (by simpa using hn) hPoly
  intro part
  exact mul_left_cancel₀ (zpow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0))
    (congrFun hCoeffs part)

end Langlands.BaseChange
