import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

/-! # Finite products of summable families and coefficient derivations -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace Langlands.Algebra

open HahnSeries

variable {Γ : Type*} [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ]

section Products

variable {A β : Type*} [CommSemiring A]

private def finProductFamily : ∀ {n : ℕ}, (Fin n → SummableFamily Γ A β) →
    SummableFamily Γ A (Fin n → β)
  | 0, _ => SummableFamily.const _ 1
  | n + 1, s => (SummableFamily.mul (s 0) (finProductFamily fun i : Fin n => s i.succ)).Equiv
      (Fin.consEquiv fun _ => β)

private theorem finProductFamily_apply {n : ℕ} (s : Fin n → SummableFamily Γ A β)
    (f : Fin n → β) : finProductFamily s f = ∏ i, s i (f i) := by
  induction n with
  | zero => simp [finProductFamily]
  | succ n ih =>
    simp only [finProductFamily, SummableFamily.Equiv_toFun, Fin.consEquiv_symm_apply,
      SummableFamily.mul_toFun, Fin.prod_univ_succ, ih, Fin.tail]

private theorem finProductFamily_hsum {n : ℕ} (s : Fin n → SummableFamily Γ A β) :
    (finProductFamily s).hsum = ∏ i, (s i).hsum := by
  induction n with
  | zero => simp [finProductFamily]
  | succ n ih =>
    simp only [finProductFamily, SummableFamily.hsum_equiv, SummableFamily.hsum_mul,
      Fin.prod_univ_succ, ih]

variable {I : Type*} [Fintype I]

/-- Multiply finitely many summable families pointwise, with one independent index
for each factor. -/
def hahnProductFamily (s : I → SummableFamily Γ A β) : SummableFamily Γ A (I → β) :=
  let e := Fintype.equivFin I
  (finProductFamily fun i => s (e.symm i)).Equiv (e.symm.arrowCongr (Equiv.refl β))

@[simp]
theorem hahnProductFamily_apply (s : I → SummableFamily Γ A β) (f : I → β) :
    hahnProductFamily s f = ∏ i, s i (f i) := by
  rw [hahnProductFamily, SummableFamily.Equiv_toFun, finProductFamily_apply]
  exact Fintype.prod_equiv (Fintype.equivFin I).symm _ _ fun _ => rfl

@[simp]
theorem hahnProductFamily_hsum (s : I → SummableFamily Γ A β) :
    (hahnProductFamily s).hsum = ∏ i, (s i).hsum := by
  rw [hahnProductFamily, SummableFamily.hsum_equiv, finProductFamily_hsum]
  exact Fintype.prod_equiv (Fintype.equivFin I).symm _ _ fun _ => rfl

end Products

section Coefficients

variable {k A B : Type*} [CommSemiring k] [CommSemiring A] [CommSemiring B]
  [Algebra k A] [Algebra k B]

/-- Apply an algebra homomorphism to each Hahn series coefficient. -/
def hahnCoeffAlgHom (f : A →ₐ[k] B) : HahnSeries Γ A →ₐ[k] HahnSeries Γ B where
  toFun x := x.map f
  map_one' := HahnSeries.map_one f.toRingHom.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul f.toRingHom.toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero f.toRingHom.toZeroHom
  map_add' _ _ := HahnSeries.map_add f.toRingHom.toAddMonoidHom
  commutes' c := by
    change (HahnSeries.single 0 (algebraMap k A c) : HahnSeries Γ A).map f =
      HahnSeries.single 0 (algebraMap k B c)
    rw [show (HahnSeries.single 0 (algebraMap k A c) : HahnSeries Γ A).map f =
      HahnSeries.single 0 (f (algebraMap k A c)) from HahnSeries.map_single f.toRingHom.toZeroHom,
      f.commutes]

@[simp]
theorem hahnCoeffAlgHom_coeff (f : A →ₐ[k] B) (x : HahnSeries Γ A) (r : Γ) :
    (hahnCoeffAlgHom f x).coeff r = f (x.coeff r) := rfl

@[simp]
theorem hahnCoeffAlgHom_single (f : A →ₐ[k] B) (r : Γ) (a : A) :
    hahnCoeffAlgHom f (HahnSeries.single r a) = HahnSeries.single r (f a) :=
  HahnSeries.map_single f.toRingHom.toZeroHom

variable (D : Derivation k A A)

omit [AddCommMonoid Γ] [IsOrderedCancelAddMonoid Γ] in
private theorem support_map_derivation (x : HahnSeries Γ A) :
    (x.map D.toLinearMap).support ⊆ x.support := by
  intro r hr
  simp only [HahnSeries.mem_support, HahnSeries.map_coeff] at hr ⊢
  exact fun h => hr (by rw [h, map_zero])

/-- Apply a coefficient derivation term by term. The sums in the Leibniz rule
can both be taken over the original supports. -/
def hahnCoeffDerivation : Derivation k (HahnSeries Γ A) (HahnSeries Γ A) where
  toFun x := x.map D.toLinearMap
  map_add' _ _ := HahnSeries.map_add D.toLinearMap.toAddMonoidHom
  map_smul' _ _ := HahnSeries.map_smul D.toLinearMap
  map_one_eq_zero' := by
    apply HahnSeries.ext
    funext r
    change D ((1 : HahnSeries Γ A).coeff r) = 0
    by_cases hr : r = 0 <;> simp [HahnSeries.coeff_one, hr]
  leibniz' x y := by
    apply HahnSeries.ext
    funext r
    change D ((x * y).coeff r) =
      (x * y.map D.toLinearMap + y * x.map D.toLinearMap).coeff r
    rw [mul_comm y, HahnSeries.coeff_add,
      HahnSeries.coeff_mul_right' y.isPWO_support (support_map_derivation D y),
      HahnSeries.coeff_mul_left' x.isPWO_support (support_map_derivation D x),
      HahnSeries.coeff_mul, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_
    simp only [D.leibniz, HahnSeries.map_coeff, smul_eq_mul, mul_comm]
    rfl

@[simp]
theorem hahnCoeffDerivation_coeff (x : HahnSeries Γ A) (r : Γ) :
    (hahnCoeffDerivation D x).coeff r = D (x.coeff r) := rfl

@[simp]
theorem hahnCoeffDerivation_single (r : Γ) (a : A) :
    hahnCoeffDerivation D (HahnSeries.single r a) = HahnSeries.single r (D a) :=
  HahnSeries.map_single D.toLinearMap.toAddMonoidHom.toZeroHom

theorem hahnCoeffDerivation_hsum {β : Type*} (s : SummableFamily Γ A β) (r : Γ) :
    (hahnCoeffDerivation D s.hsum).coeff r = ∑ᶠ i, D ((s i).coeff r) := by
  rw [hahnCoeffDerivation_coeff, SummableFamily.coeff_hsum]
  exact D.toLinearMap.toAddMonoidHom.map_finsum (s.finite_co_support r)

end Coefficients

end Langlands.Algebra
