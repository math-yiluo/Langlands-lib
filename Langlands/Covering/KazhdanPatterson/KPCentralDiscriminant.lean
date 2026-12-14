import Langlands.Covering.KazhdanPatterson.KPFittingDiscriminant
import Langlands.HarmonicAnalysis.UnitConjugation.RegularSet
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.LinearAlgebra.Semisimple

/-! # The adjoint discriminant under central multiplication -/

noncomputable section
namespace Langlands.KazhdanPatterson

open Module HarmonicAnalysis.UnitConjugation IdempotentCentralizer

variable {F A : Type*} [Field F] [Ring A] [Algebra F A] [FiniteDimensional F A]

section Polynomial
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The polynomial representing the adjoint discriminant after a linear substitution. -/
def kpAdjointSubstitution (D : Module.End F A) : MvPolynomial (Fin (finrank F A)) F :=
  (LinearMap.polyCharpoly ((LieAlgebra.ad F A).toLinearMap.comp D) (Module.finBasis F A)).coeff
    (lieAlgebraRank F A)

theorem kpAdjointSubstitution_eval (D : Module.End F A) (x : A) :
    MvPolynomial.eval ((Module.finBasis F A).equivFun x) (kpAdjointSubstitution D) =
      adjointEta F (D x) := by
  rw [kpAdjointSubstitution, Basis.equivFun_apply, LinearMap.polyCharpoly_coeff_eval,
    adjointEta, adjointEndomorphism_eq_ad]
  rfl

end Polynomial

private theorem constant_factor [Infinite F] {ι : Type*} [Fintype ι] (c : ι → F)
    (D : Module.End F A) (h : ∀ x : A, ∃ i, adjointEta F (D x) = c i * adjointEta F x) :
    ∃ i, ∀ x : A, adjointEta F (D x) = c i * adjointEta F x := by
  classical
  let P := fun i => kpAdjointSubstitution D - MvPolynomial.C (c i) *
    kpAdjointSubstitution (1 : Module.End F A)
  have he (x : A) (i : ι) : MvPolynomial.eval ((Module.finBasis F A).equivFun x) (P i) = 0 ↔
      adjointEta F (D x) = c i * adjointEta F x := by
    simp only [P, map_sub, map_mul, MvPolynomial.eval_C, kpAdjointSubstitution_eval,
      Module.End.one_apply, sub_eq_zero]
  have hp : ∏ i, P i = 0 := by
    apply MvPolynomial.funext
    intro y
    obtain ⟨x, rfl⟩ := (Module.finBasis F A).equivFun.surjective y
    obtain ⟨i, hi⟩ := h x
    rw [map_prod, map_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ i) ((he x i).mpr hi)
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hp
  exact ⟨i, fun x => (he x i).mp (by rw [hi, map_zero])⟩

/-- If the adjoint of `D x` is `D` times the adjoint of `x`, and the two factors
commute, the change in the distinguished coefficient is independent of `x`. -/
theorem kpAdjointSubstitution_factor [Infinite F] (D : Module.End F A)
    (hs : D.IsSemisimple) (hi : Function.Injective D)
    (he : ∀ x, D * adjointEndomorphism F x = adjointEndomorphism F (D x))
    (hc : ∀ x, Commute D (adjointEndomorphism F x)) :
    ∃ c : F, c ≠ 0 ∧ ∀ x, adjointEta F (D x) = c * adjointEta F x := by
  let I := {p : Polynomial F // p.Monic ∧ p ∣ D.charpoly}
  let : Fintype I := Polynomial.fintypeSubtypeMonicDvd D.charpoly (LinearMap.charpoly_monic D).ne_zero
  let c : I → F := fun p => (-1) ^ (finrank F A - lieAlgebraRank F A) * p.val.coeff 0
  have hr (x : A) : D x ∈ regularSet F A ↔ x ∈ regularSet F A := by
    rw [mem_regularSet_iff, mem_regularSet_iff, ← he, (kpFittingDiscriminant _ _ (hc x) hi).1]
  have h (x : A) : ∃ i, adjointEta F (D x) = c i * adjointEta F x := by
    by_cases hx : x ∈ regularSet F A
    · obtain ⟨hd, Q, hQ, hdim, hcoeff⟩ := kpFittingDiscriminant _ _ (hc x) hi
      obtain ⟨R, hR, hQR⟩ := Module.End.isSemisimple_iff.mp hs Q hQ
      have hdvd : (D.restrict hQ).charpoly ∣ D.charpoly :=
        ⟨_, charpoly_eq_mul_of_isCompl D hQR hQ hR⟩
      refine ⟨⟨_, LinearMap.charpoly_monic _, hdvd⟩, ?_⟩
      rw [he] at hd hcoeff
      have ht := (mem_regularSet_iff F x).mp hx
      rw [kpMovingDimension, ht] at hdim
      rw [_root_.Polynomial.trailingCoeff, _root_.Polynomial.trailingCoeff, hd, ht,
        LinearMap.det_eq_sign_charpoly_coeff, hdim] at hcoeff
      exact hcoeff
    · have hDx : adjointEta F (D x) = 0 := not_ne_iff.mp (mt (hr x).mp hx)
      have hx' : adjointEta F x = 0 := not_ne_iff.mp hx
      exact ⟨⟨_, LinearMap.charpoly_monic D, dvd_refl _⟩, by rw [hDx, hx', mul_zero]⟩
  obtain ⟨i, hci⟩ := constant_factor c D h
  refine ⟨c i, ?_, hci⟩
  obtain ⟨x, hx⟩ := regularSet_nonempty F (A := A)
  have hn : adjointEta F (D x) ≠ 0 := (hr x).mpr hx
  exact fun hi => hn (by rw [hci, hi, zero_mul])

/-- Multiplication by a central unit with semisimple left action scales the
adjoint discriminant polynomial by one nonzero scalar. -/
theorem kpCentralDiscriminant (F : Type*) [Field F] [Infinite F] [Algebra F A]
    [FiniteDimensional F A] (s : Aˣ) (hz : ∀ x : A, Commute (s : A) x)
    (hs : (_root_.Algebra.lmul F A (s : A)).IsSemisimple) :
    ∃ c : F, c ≠ 0 ∧ ∀ x : A, adjointEta F ((s : A) * (1 + x)) = c * adjointEta F x := by
  let D := _root_.Algebra.lmul F A (s : A)
  have hd : Function.Injective D := fun _ _ h => s.mul_right_inj.mp h
  have he (x : A) : D * adjointEndomorphism F x = adjointEndomorphism F (D x) := by
    ext y
    change (s : A) * (x * y - y * x) = (s : A) * x * y - y * ((s : A) * x)
    rw [mul_sub, ← mul_assoc, ← mul_assoc, (hz y).eq, mul_assoc y]
  have hc (x : A) : Commute D (adjointEndomorphism F x) := by
    apply LinearMap.ext
    intro y
    change (s : A) * (x * y - y * x) = x * ((s : A) * y) - (s : A) * y * x
    rw [mul_sub, ← mul_assoc, ← mul_assoc, (hz x).eq, mul_assoc x]
  obtain ⟨c, hn, h⟩ := kpAdjointSubstitution_factor D hs hd he hc
  refine ⟨c, hn, fun x => (h (1 + x)).trans ?_⟩
  have h1 : adjointEndomorphism F (1 + x) = adjointEndomorphism F x := by
    ext y
    simp [add_mul, mul_add]
  rw [adjointEta, adjointEta, h1]

end Langlands.KazhdanPatterson
