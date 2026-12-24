import Langlands.Endoscopy.Weighted.DiagonalInduction
import Langlands.Endoscopy.Weighted.TameResultant
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! # Reduced discriminant in endoscopic generator coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction
open Nonstandard Ngo InvariantCoordinates MvPolynomial

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 12000

variable {D : BasedDatum} {Γ : Type*} [Group Γ] {ρ σ : Γ →* D.datum.Aut}
    {S M : Set D.I} (E : RootInduction ρ σ S M) {k : Type*} [Field k]
    (T : ToralGenerators k E.endoscopicDatum) (R : TameResultant k D.datum E.endoscopicDatum)

local notation "I" => Fin (Module.finrank ℤ D.X)

theorem exists_resultant (hw : IsUnit (Nat.card D.datum.weylGroup : k)) :
    Nonempty (TameResultant k D.datum E.endoscopicDatum) :=
  TameResultant.exists_of_unit hw ⟨rfl, fun i => ⟨i.val, rfl, rfl⟩⟩

def endoscopicDiscriminant : MvPolynomial I k :=
  T.equiv.symm (rootDiscriminant k E.endoscopicDatum)

def resultantPolynomial : MvPolynomial I k := T.equiv.symm R.value

/-- The product with just one copy of each complementary factor. -/
def reducedDiscriminant : MvPolynomial I k :=
  E.endoscopicDiscriminant T * E.resultantPolynomial T R

theorem reducedDiscriminant_squarefree : Squarefree (E.reducedDiscriminant T R) := by
  intro z hz
  have hd := map_dvd T.equiv hz
  simp only [map_mul, reducedDiscriminant, endoscopicDiscriminant, resultantPolynomial,
    AlgEquiv.apply_symm_apply] at hd
  simpa only [AlgEquiv.symm_apply_apply] using (R.reduced _ hd).map T.equiv.symm

theorem endoscopicDiscriminant_weight :
    IsWeightedHomogeneous T.degree (E.endoscopicDiscriminant T) (Nat.card S) := by
  let _ := Fintype.ofFinite S
  let B := Module.finBasis ℤ D.X
  rw [weighted_iff T B, endoscopicDiscriminant, T.equiv.apply_symm_apply,
    rootDiscriminant_val, map_prod]
  simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Nat.card_eq_fintype_card]
    using IsHomogeneous.prod Finset.univ
      (fun i => toralCoordinates k B (toralLinear k (E.endoscopicDatum.root i)))
      (fun _ => 1) (fun _ _ => toralLinear_homogeneous B _)

theorem resultantPolynomial_weight :
    IsWeightedHomogeneous T.degree (E.resultantPolynomial T R) R.half.card := by
  let B := Module.finBasis ℤ D.X
  rw [weighted_iff T B, resultantPolynomial, T.equiv.apply_symm_apply, R.factors, map_prod]
  simpa only [Finset.sum_const, smul_eq_mul, mul_one] using IsHomogeneous.prod R.half
    (fun x => toralCoordinates k B (toralLinear k x))
    (fun _ => 1) (fun _ _ => toralLinear_homogeneous B _)

theorem reducedDiscriminant_weight :
    IsWeightedHomogeneous T.degree (E.reducedDiscriminant T R) (Nat.card S + R.half.card) :=
  (E.endoscopicDiscriminant_weight T).mul (E.resultantPolynomial_weight T R)

theorem ambientDiscriminant_factorization :
    E.endoscopicChart.ambientDiscriminant T = E.endoscopicDiscriminant T *
      (-1) ^ R.half.card * E.resultantPolynomial T R ^ 2 := by
  have he : (E.endoscopicChart.functions k).toAlgHom = AlgHom.id k (toralAlgebra k D.X) := by
    apply toralAlgHom_ext
    intro x
    rw [AlgEquiv.coe_toAlgHom, LeviQuotientChart.functions_linear]
    rfl
  apply T.equiv.injective
  simp only [LeviQuotientChart.ambientDiscriminant, endoscopicDiscriminant, resultantPolynomial,
    map_mul, map_neg, map_one, map_pow, AlgEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [LeviQuotientChart.restrictInvariant_val]
  exact (DFunLike.congr_fun he _).trans R.ambient

theorem reducedDiscriminant_sq :
    E.reducedDiscriminant T R ^ 2 = E.endoscopicChart.ambientDiscriminant T *
      (-1) ^ R.half.card * E.endoscopicDiscriminant T := by
  rw [E.ambientDiscriminant_factorization T R, reducedDiscriminant]
  have h : ((-1 : MvPolynomial I k) ^ R.half.card) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_sq, one_pow, one_pow]
  conv => lhs; rw [← mul_one (_ ^ 2), ← h]
  ring

theorem totalDegree_reducedDiscriminant :
    (E.reducedDiscriminant T R).totalDegree ≤ Nat.card D.I := by
  apply le_trans _ (E.endoscopicChart.totalDegree_ambientDiscriminant T)
  apply totalDegree_le_of_dvd_of_isDomain
  · rw [E.ambientDiscriminant_factorization T R, reducedDiscriminant]
    exact ⟨(-1) ^ R.half.card * E.resultantPolynomial T R, by ring⟩
  · intro h
    apply pow_ne_zero 2 (E.reducedDiscriminant_squarefree T R).ne_zero
    rw [E.reducedDiscriminant_sq T R, h, zero_mul, zero_mul]

theorem reducedDiscriminant_action (γ : Γ) :
    action T E.endoscopicAction γ (E.reducedDiscriminant T R) = E.reducedDiscriminant T R ∨
    action T E.endoscopicAction γ (E.reducedDiscriminant T R) = -E.reducedDiscriminant T R := by
  have h : action T E.endoscopicAction γ (E.endoscopicDiscriminant T) =
      E.endoscopicDiscriminant T := by
    rw [action_apply, endoscopicDiscriminant, T.equiv.apply_symm_apply,
      invariantTransport_discriminant]
  apply eq_or_eq_neg_of_sq_eq_sq
  rw [← map_pow, E.reducedDiscriminant_sq T R, map_mul, map_mul, map_pow, map_neg, map_one,
    E.endoscopic_matches.ambientDiscriminant T γ, h]

theorem aeval_reducedDiscriminant_ne_zero_iff {A : Type*} [CommRing A] [IsDomain A]
    [Algebra k A] (v : Fin (Module.finrank ℤ D.X) → A) :
    aeval v (E.reducedDiscriminant T R) ≠ 0 ↔
      aeval v (E.endoscopicChart.ambientDiscriminant T) ≠ 0 := by
  rw [E.ambientDiscriminant_factorization T R, reducedDiscriminant]
  simp

end Langlands.Endoscopy.Weighted.RootInduction
