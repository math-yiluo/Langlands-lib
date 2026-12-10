import Langlands.Representation.RealReductive.UnitaryCartanTriangularRelations
import Langlands.Representation.RealReductive.UnitaryLieCollisionDilation

/-!
# Degree bounds modulo the Cartan characteristic ideal

Homogeneous monomials reduce by decreasing coordinate weight. At the
Vandermonde degree only one bounded monomial can remain, and every higher
homogeneous degree vanishes modulo the ideal.
-/

open MvPolynomial
open scoped BigOperators Classical

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ}

local notation "Idx" => ι × Fin n
local notation "Symbols" => MvPolynomial Idx ℂ
local notation "I" => unitaryCartanCharacteristicIdeal ι n
local notation "m" => unitaryLieCollisionDegree ι n

/-- In each block the top bounded monomial has the descending exponents
`n - 1, n - 2, …, 0`. -/
def unitaryCartanTopExponent : Idx →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun b => n - 1 - b.2.val

@[simp]
theorem unitaryCartanTopExponent_apply (b : Idx) :
    unitaryCartanTopExponent b = n - 1 - b.2.val := by
  simp [unitaryCartanTopExponent]

theorem degree_unitaryCartanTopExponent :
    (unitaryCartanTopExponent (ι := ι) (n := n)).degree = m := by
  simp only [Finsupp.degree_eq_sum, unitaryLieCollisionDegree, collisionRoots,
    Finset.card_filter, Pi.zero_apply, and_true, Fintype.sum_prod_type,
    unitaryCartanTopExponent_apply]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_boole]
  have h : Finset.univ.filter (fun b => a < b) = Finset.Ioi a := by ext b; simp
  rw [h, Fin.card_Ioi]
  norm_cast

/-- The monomial of maximal degree with the exponents bounded by the
triangular relations. -/
def unitaryCartanTopSymbol : Symbols := monomial unitaryCartanTopExponent 1

private theorem monomial_mem_of_bounded
    (S : Submodule ℂ Symbols) (hI : ∀ q ∈ I, q ∈ S) (j : ℕ)
    (hB : ∀ d : Idx →₀ ℕ, d.degree = j → d ≤ unitaryCartanTopExponent → monomial d 1 ∈ S)
    (d : Idx →₀ ℕ) (hd : d.degree = j) :
    monomial d 1 ∈ S := by
  induction hm : Finsupp.weight unitaryCartanCoordinateWeight d using Nat.strong_induction_on
      generalizing d with
  | h w ih =>
    by_cases h : d ≤ unitaryCartanTopExponent
    · exact hB d hd h
    have hb' : ∃ b : Idx, unitaryCartanTopExponent b < d b := by
      simpa only [Finsupp.le_def, not_forall, not_le] using h
    obtain ⟨b, hb⟩ := hb'
    let k := n - b.2.val
    let e := Finsupp.single b k
    let r := d - e
    have hk : k ≤ d b := by
      rw [unitaryCartanTopExponent_apply] at hb
      have := b.2.isLt
      omega
    have he : e ≤ d := by
      intro a
      by_cases ha : a = b
      · subst a
        simpa [e] using hk
      · simp [e, Ne.symm ha]
    have hr : r + e = d := tsub_add_cancel_of_le he
    have hdeg : r.degree + k = j := by
      rw [← hr, map_add, show e.degree = k from Finsupp.degree_single _ _] at hd
      exact hd
    have hwt : Finsupp.weight unitaryCartanCoordinateWeight r +
        k * unitaryCartanCoordinateWeight b = w := by
      rw [← hr, map_add, show Finsupp.weight unitaryCartanCoordinateWeight e =
        k * unitaryCartanCoordinateWeight b from Finsupp.weight_single _ _ _] at hm
      exact hm
    obtain ⟨Q, hQ, hQwt, hQI⟩ := exists_unitaryCartanTriangularRelation b.1 b.2
    have hsum : monomial d 1 + monomial r 1 * Q ∈ S := by
      apply hI
      rw [← hr, ← mul_one (1 : ℂ), ← monomial_mul_monomial, ← X_pow_eq_monomial]
      rw [one_mul, ← mul_add]
      exact Ideal.mul_mem_left _ _ hQI
    have hterm : monomial r 1 * Q ∈ S := by
      rw [Q.as_sum, Finset.mul_sum]
      refine S.sum_mem fun a ha => ?_
      have hda : a.degree = k := by
        rw [Finsupp.degree_eq_weight_one]
        exact hQ (mem_support_iff.mp ha)
      have hw : Finsupp.weight unitaryCartanCoordinateWeight (r + a) < w := by
        rw [map_add, ← hwt]
        exact Nat.add_lt_add_left (hQwt a ha) _
      have ht := ih _ hw (r + a) (by rwa [map_add, hda]) rfl
      simpa only [monomial_mul_monomial, one_mul, smul_monomial, smul_eq_mul, mul_one]
        using S.smul_mem (Q.coeff a) ht
    exact (S.add_mem_iff_left hterm).mp hsum

private theorem homogeneous_mem_of_bounded
    (S : Submodule ℂ Symbols) (hI : ∀ q ∈ I, q ∈ S) {j : ℕ}
    (hB : ∀ d : Idx →₀ ℕ, d.degree = j → d ≤ unitaryCartanTopExponent → monomial d 1 ∈ S)
    {P : Symbols} (hP : P.IsHomogeneous j) :
    P ∈ S := by
  rw [P.as_sum]
  refine S.sum_mem fun a ha => ?_
  have hda : a.degree = j := by
    rw [Finsupp.degree_eq_weight_one]
    exact hP (mem_support_iff.mp ha)
  simpa only [smul_monomial, smul_eq_mul, mul_one] using
    S.smul_mem (P.coeff a) (monomial_mem_of_bounded S hI j hB a hda)

/-- Every homogeneous symbol of degree above the Vandermonde degree belongs
to the Cartan characteristic ideal. -/
theorem mem_unitaryCartanCharacteristicIdeal_of_degree_gt {j : ℕ} (hj : m < j)
    {P : Symbols} (hP : P.IsHomogeneous j) : P ∈ I := by
  refine homogeneous_mem_of_bounded (Submodule.restrictScalars ℂ I) (fun _ h => h)
    (fun d hd hle => ?_) hP
  have hdeg := Finsupp.degree_mono hle
  rw [hd, degree_unitaryCartanTopExponent] at hdeg
  exact (hj.not_ge hdeg).elim

/-- In the Vandermonde degree every homogeneous symbol is congruent to
a multiple of the top bounded monomial. -/
theorem exists_unitaryCartanTopRemainder {P : Symbols} (hP : P.IsHomogeneous m) :
    ∃ c : ℂ, P - c • unitaryCartanTopSymbol ∈ I := by
  let S := Submodule.restrictScalars ℂ I ⊔ ℂ ∙ (unitaryCartanTopSymbol : Symbols)
  have hS : P ∈ S := by
    refine homogeneous_mem_of_bounded S (fun _ h => Submodule.mem_sup_left h)
      (fun d hd hle => ?_) hP
    obtain ⟨r, hr⟩ := le_iff_exists_add.mp hle
    have hzero : r.degree = 0 := by
      have h := degree_unitaryCartanTopExponent (ι := ι) (n := n)
      rw [hr, map_add, hd] at h
      omega
    have hr0 := (Finsupp.degree_eq_zero_iff r).mp hzero
    have he : unitaryCartanTopExponent = d := by simpa [hr0] using hr
    rw [← he]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  obtain ⟨Q, hQ, q, hq, he⟩ := Submodule.mem_sup.mp hS
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hq
  refine ⟨c, ?_⟩
  rw [hc, ← he, add_sub_cancel_right]
  exact hQ

end

end Langlands.RealReductive
