import Langlands.Correspondence.Laumon.WeilCompactEuler
import WeilConjectures.WeilSheaf.LFunction
import WeilConjectures.ZetaLinearAlgebra.FrobeniusModule.TraceSeries
import WeilConjectures.Mathlib.RingTheory.PowerSeries.Inverse

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry PowerSeries

namespace Langlands.Henniart.Laumon

variable {k : Type u} [Field k] [Finite k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]

local notation "E" => PadicAlgCl ℓ

private def cohomologyProduct (F : WeilSheaf k ℓ X) (s : Finset ℤ) : Polynomial E :=
  ∏ i ∈ s, (F.compactlySupportedCohomology i).localPolynomial

private lemma cohomologyPolynomial_ne_zero (F : WeilSheaf k ℓ X) (i : ℤ) :
    (F.compactlySupportedCohomology i).localPolynomial ≠ 0 :=
  Polynomial.leadingCoeff_ne_zero.mp (F.compactlySupportedCohomology i).leadingCoeff_localPolynomial_ne_zero

private lemma cohomologyProduct_ne_zero (F : WeilSheaf k ℓ X) (s : Finset ℤ) :
    cohomologyProduct F s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ cohomologyPolynomial_ne_zero F i

private lemma cohomologyProduct_degree (F : WeilSheaf k ℓ X) (s : Finset ℤ) :
    (cohomologyProduct F s).natDegree =
      ∑ i ∈ s, Module.finrank E (F.compactlySupportedCohomology i).carrier := by
  rw [cohomologyProduct, Polynomial.natDegree_prod _ _ (fun i _ ↦ cohomologyPolynomial_ne_zero F i)]
  simp only [FrobeniusModule.natDegree_localPolynomial]

private lemma euler_eq_degree_sub (F : WeilSheaf k ℓ X) (s : Finset ℤ)
    (hs : ∀ i ∉ s, Subsingleton (F.compactlySupportedCohomology i).carrier) :
    (WeilSheaf.toComplex.obj F).compactEulerCharacteristic =
      ((cohomologyProduct F (s.filter Even)).natDegree : ℤ) -
        (cohomologyProduct F (s.filter fun i ↦ ¬Even i)).natDegree := by
  classical
  change (∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (Module.finrank E
    (F.compactlySupportedCohomology i).carrier : ℤ)) = _
  rw [finsum_eq_sum_of_support_subset _ (s := s) (by
    intro i hi
    by_contra hn
    have := hs i hn
    exact hi (by simp [Module.finrank_zero_of_subsingleton])), cohomologyProduct_degree,
    cohomologyProduct_degree, ← Finset.sum_filter_add_sum_filter_not s Even]
  push_cast
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    simp [Int.negOnePow_even i (Finset.mem_filter.mp hi).2]
  · apply Finset.sum_congr rfl
    intro i hi
    simp [Int.negOnePow_odd i (Int.not_even_iff_odd.mp (Finset.mem_filter.mp hi).2)]

private abbrev inverseDeterminant (F : WeilSheaf k ℓ X) (s : Finset ℤ) : PowerSeries E :=
  (LinearMap.alternatingCharpolyRevProd s
    (fun i ↦ (F.compactlySupportedCohomology i).frobeniusEnd) 1)⁻¹

private lemma inverseDeterminant_mul_even (F : WeilSheaf k ℓ X) (s : Finset ℤ) :
    inverseDeterminant F s * (cohomologyProduct F (s.filter Even) : PowerSeries E) =
      (cohomologyProduct F (s.filter fun i ↦ ¬Even i) : PowerSeries E) := by
  classical
  let A := LinearMap.alternatingCharpolyRevProd s
    (fun i ↦ (F.compactlySupportedCohomology i).frobeniusEnd) 1
  have hA : constantCoeff A = 1 := LinearMap.constantCoeff_alternatingCharpolyRevProd _ _ one_ne_zero
  have hprod (t : Finset ℤ) : (cohomologyProduct F t : PowerSeries E) =
      ∏ i ∈ t, ((F.compactlySupportedCohomology i).localPolynomial : PowerSeries E) :=
    map_prod Polynomial.coeToPowerSeries.ringHom _ _
  have heq : A * (cohomologyProduct F (s.filter fun i ↦ ¬Even i) : PowerSeries E) =
      (cohomologyProduct F (s.filter Even) : PowerSeries E) := by
    dsimp only [A]
    rw [hprod, hprod, Finset.prod_filter, Finset.prod_filter,
      LinearMap.alternatingCharpolyRevProd, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : Even i
    · simp [h, FrobeniusModule.localPolynomial]
    · simpa [h, FrobeniusModule.localPolynomial, -Polynomial.constantCoeff_coe] using
        PowerSeries.inv_mul_cancel ((F.compactlySupportedCohomology i).localPolynomial : PowerSeries E)
          (by simp)
  change A⁻¹ * _ = _
  rw [← heq, ← mul_assoc, PowerSeries.inv_mul_cancel _ (by rw [hA]; exact one_ne_zero), one_mul]

private lemma map_inverseDeterminant (F G : WeilSheaf k ℓ X) (σ : E →+* E)
    (h : ∀ x : X.finitePoints, (F.stalk x).localPolynomial.map σ = (G.stalk x).localPolynomial)
    {s t : Finset ℤ} (hs : ∀ i ∉ s, Subsingleton (F.compactlySupportedCohomology i).carrier)
    (ht : ∀ i ∉ t, Subsingleton (G.compactlySupportedCohomology i).carrier) :
    PowerSeries.map σ (inverseDeterminant F s) = inverseDeterminant G t := by
  classical
  ext n
  let P := ((X ↘ Spec (.of k)).finite_setOf_degreeOver_le n).toFinset
  have hP (x : X.finitePoints) (hx : (X ↘ Spec (.of k)).degreeOver x.1 ≤ n) : x ∈ P :=
    ((X ↘ Spec (.of k)).finite_setOf_degreeOver_le n).mem_toFinset.mpr hx
  rw [PowerSeries.coeff_map, ← F.coeff_prod_inv_localPolynomial_stalk hs n P hP,
    ← G.coeff_prod_inv_localPolynomial_stalk ht n P hP, ← PowerSeries.coeff_map, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rw [PowerSeries.map_inv, ← Polynomial.polynomial_map_coe, Polynomial.map_comp, h,
    Polynomial.map_pow, Polynomial.map_X]

private lemma exists_cohomologySupport (F : WeilSheaf k ℓ X) :
    ∃ s : Finset ℤ, ∀ i ∉ s, Subsingleton (F.compactlySupportedCohomology i).carrier := by
  obtain ⟨a, b, hab⟩ := WeilComplex.exists_subsingleton_compactlySupportedCohomology
    (WeilSheaf.toComplex.obj F)
  exact ⟨Finset.Icc a b, fun i hi ↦ hab i (by simpa only [Finset.mem_Icc, not_and_or,
    not_le] using hi)⟩

/-- Coefficientwise conjugate local Frobenius polynomials give equal compact-support
Euler characteristics for Weil sheaves over a finite field. -/
def FrobeniusPolynomialEulerStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]
    (F G : WeilSheaf k ℓ X) (σ : PadicAlgCl ℓ →+* PadicAlgCl ℓ),
    (∀ x : X.finitePoints, (F.stalk x).localPolynomial.map σ = (G.stalk x).localPolynomial) →
      (WeilSheaf.toComplex.obj F).compactEulerCharacteristic =
        (WeilSheaf.toComplex.obj G).compactEulerCharacteristic

/-- The arithmetic trace formula identifies the formal Euler products. Cross-multiplication
of the cohomological polynomials preserves the difference of the two degrees. -/
theorem frobeniusPolynomialEuler : FrobeniusPolynomialEulerStatement.{u} := by
  intro k _ _ ℓ _ _ X _ _ _ _ F G σ h
  classical
  obtain ⟨s, hs⟩ := exists_cohomologySupport F
  obtain ⟨t, ht⟩ := exists_cohomologySupport G
  let EF := cohomologyProduct F (s.filter Even)
  let OF := cohomologyProduct F (s.filter fun i ↦ ¬Even i)
  let EG := cohomologyProduct G (t.filter Even)
  let OG := cohomologyProduct G (t.filter fun i ↦ ¬Even i)
  have hF : inverseDeterminant F s * (EF : PowerSeries (PadicAlgCl ℓ)) = (OF : PowerSeries (PadicAlgCl ℓ)) :=
    inverseDeterminant_mul_even F s
  have hG : inverseDeterminant G t * (EG : PowerSeries (PadicAlgCl ℓ)) = (OG : PowerSeries (PadicAlgCl ℓ)) :=
    inverseDeterminant_mul_even G t
  have hpoly : OF.map σ * EG = EF.map σ * OG := by
    apply Polynomial.coe_injective (PadicAlgCl ℓ)
    simp only [Polynomial.coe_mul, Polynomial.polynomial_map_coe]
    rw [← hF, ← hG, map_mul, map_inverseDeterminant F G σ h hs ht]
    ring
  have hdeg := congrArg Polynomial.natDegree hpoly
  rw [Polynomial.natDegree_mul ((Polynomial.map_ne_zero_iff σ.injective).mpr
      (cohomologyProduct_ne_zero F _)) (cohomologyProduct_ne_zero G _),
    Polynomial.natDegree_mul ((Polynomial.map_ne_zero_iff σ.injective).mpr
      (cohomologyProduct_ne_zero F _)) (cohomologyProduct_ne_zero G _),
    Polynomial.natDegree_map, Polynomial.natDegree_map] at hdeg
  rw [euler_eq_degree_sub F s hs, euler_eq_degree_sub G t ht]
  change (EF.natDegree : ℤ) - OF.natDegree = (EG.natDegree : ℤ) - OG.natDegree
  change OF.natDegree + EG.natDegree = EF.natDegree + OG.natDegree at hdeg
  omega

end Langlands.Henniart.Laumon
