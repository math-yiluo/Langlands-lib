import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Multiset.Sort
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-! # The polynomial realization of the incidence-table pairing -/

noncomputable section

namespace Langlands.BaseChange

open MvPolynomial

universe u v

variable {σ ι R : Type*} [Fintype σ] [Fintype ι] [CommSemiring R]

/-- A zero-one table with row set `σ` and prescribed column sums. Each column is
represented by the set of rows where its entry is one. -/
abbrev IncidenceColumns (σ : Type*) {ι : Type*} (sizes : ι → ℕ) :=
  ∀ j, {t : Finset σ // t.card = sizes j}

/-- The row sums of a zero-one table, as a monomial exponent vector. -/
def incidenceExponents {sizes : ι → ℕ} (columns : IncidenceColumns σ sizes) : σ →₀ ℕ :=
  ∑ j, ∑ i ∈ (columns j).val, Finsupp.single i 1

omit [Fintype σ] in
/-- The sum of the row sums is the sum of the column sums. -/
theorem incidenceExponents_degree {sizes : ι → ℕ} (columns : IncidenceColumns σ sizes) :
    (incidenceExponents columns).degree = ∑ j, sizes j := by
  simp only [incidenceExponents, map_sum, Finsupp.degree_single, Finset.sum_const,
    nsmul_eq_mul, Nat.cast_id, mul_one]
  exact Finset.sum_congr rfl fun j _ => (columns j).property

/-- Count the zero-one tables with the given column sizes and row sums. -/
def incidenceCount (sizes : ι → ℕ) (rows : σ →₀ ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun t : IncidenceColumns σ sizes => incidenceExponents t = rows).card

open Classical in
private theorem prod_esymm_eq_sum_incidence (sizes : ι → ℕ) :
    (∏ j, esymm σ R (sizes j)) =
      ∑ t : IncidenceColumns σ sizes, monomial (incidenceExponents t) 1 := by
  classical
  simp_rw [esymm_eq_sum_subtype, Fintype.prod_sum, X, ← monomial_sum_one, incidenceExponents]

/-- The coefficient of a product of elementary symmetric polynomials counts
zero-one tables with the corresponding row and column sums. -/
theorem coeff_prod_esymm_eq_incidenceCount (sizes : ι → ℕ) (rows : σ →₀ ℕ) :
    (∏ j, esymm σ R (sizes j)).coeff rows = (incidenceCount sizes rows : R) := by
  classical
  rw [prod_esymm_eq_sum_incidence, coeff_sum]
  simp only [coeff_monomial, incidenceCount, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_one]

/-- The homogeneous polynomial representing a sum in the elementary symmetric basis. -/
def howeGermPolynomial {n : ℕ} (germs : n.Partition → R) : MvPolynomial σ R :=
  ∑ part, C (germs part) * esymmPart σ R part

/-- Enumerate the positively sized columns of the table associated to a partition. -/
def partitionColumnSizes {n : ℕ} (part : n.Partition) :
    Fin part.parts.sort.length → ℕ := fun j => part.parts.sort[j]

private theorem esymmPart_eq_prod_columns {n : ℕ} (part : n.Partition) :
    esymmPart σ R part = ∏ j, esymm σ R (partitionColumnSizes part j) := by
  unfold esymmPart partitionColumnSizes
  calc
    (part.parts.map (esymm σ R)).prod = (part.parts.sort.map (esymm σ R)).prod := by
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.sort_eq]
    _ = _ := (Fin.prod_univ_fun_getElem part.parts.sort (esymm σ R)).symm

private theorem sum_partitionColumnSizes {n : ℕ} (part : n.Partition) :
    ∑ j, partitionColumnSizes part j = n := by
  unfold partitionColumnSizes
  calc
    _ = part.parts.sort.sum := Fin.sum_univ_getElem _
    _ = n := by rw [← Multiset.sum_coe, Multiset.sort_eq, part.parts_sum]

/-- The coefficient interpretation of the pairings used in Waldspurger V 11
and VII 2. A sum in the elementary basis has degree the partition rank,
and its monomial coefficients are the corresponding sums of incidence counts. -/
def HoweGermPolynomialPairingStatement : Prop :=
  ∀ (σ : Type u) [Fintype σ] (R : Type v) [CommSemiring R] (n : ℕ) (germs : n.Partition → R),
    (howeGermPolynomial (σ := σ) germs).IsHomogeneous n ∧
    ∀ a : σ →₀ ℕ, (howeGermPolynomial germs).coeff a =
      ∑ part, germs part * (incidenceCount (partitionColumnSizes part) a : R)

/-- Expand the elementary basis products into monomials indexed by zero-one tables. -/
theorem howeGermPolynomialPairing : HoweGermPolynomialPairingStatement.{u, v} := by
  classical
  intro σ _ R _ n germs
  constructor
  · unfold howeGermPolynomial
    apply IsHomogeneous.sum
    intro part _
    apply IsHomogeneous.C_mul
    rw [esymmPart_eq_prod_columns, prod_esymm_eq_sum_incidence]
    apply IsHomogeneous.sum
    intro columns _
    exact isHomogeneous_monomial _ ((incidenceExponents_degree columns).trans
      (sum_partitionColumnSizes part))
  · intro a
    simp only [howeGermPolynomial, coeff_sum, coeff_C_mul, esymmPart_eq_prod_columns,
      coeff_prod_esymm_eq_incidenceCount]

end Langlands.BaseChange
