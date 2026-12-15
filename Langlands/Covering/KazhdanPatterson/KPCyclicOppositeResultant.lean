import Langlands.BaseChange.CyclicInductionResultant
import Langlands.BaseChange.CyclicNormDeterminant
import Langlands.ClassFieldTheory.Local.GaloisNormOrder

/-! # Opposite conjugates in the valuation of a cyclic resultant -/

noncomputable section
namespace Langlands.KazhdanPatterson.EllipticStar
open BaseChange ValuativeRel

variable {d m : ℕ}

private theorem cyclic_prod [NeZero d] {M : Type*} [CommMonoid M] (a : Fin d → Fin d → M)
    (hs : ∀ i j, a i j = a j i) (ht : ∀ k i j, a (k+i) (k+j) = a i j) :
    (∏ i, ∏ j ∈ Finset.Ioi i, a i j) ^ 2 =
      ((∏ j : Fin d, if j < -j then a 0 j else 1) ^ 2 *
        ∏ j : Fin d, if j ≠ 0 ∧ j = -j then a 0 j else 1) ^ d := by
  have hrow (i : Fin d) : (∏ j ∈ ({i} : Finset (Fin d))ᶜ, a j i) =
      ∏ j ∈ ({0} : Finset (Fin d))ᶜ, a 0 j := by
    refine Finset.prod_bij (fun j _ => j - i) ?_ ?_ ?_ ?_
    · intro j hj
      simpa only [Finset.mem_compl, Finset.mem_singleton, sub_eq_zero] using hj
    · intro j _ k _ hjk
      exact sub_left_injective hjk
    · intro k hk
      refine ⟨k + i, ?_, add_sub_cancel_right k i⟩
      simpa using hk
    · intro j _
      rw [hs]
      simpa only [add_zero, add_comm i (j-i), sub_add_cancel] using ht i 0 (j-i)
  have hs' (i : Fin d) : a 0 (-i) = a 0 i := by
    rw [← ht i 0 (-i), add_zero, add_neg_cancel, hs]
  have hp : (∏ j : Fin d, if -j < j then a 0 j else 1) =
      ∏ j : Fin d, if j < -j then a 0 j else 1 := by
    refine Fintype.prod_equiv (Equiv.neg _) _ _ ?_
    intro j
    simp only [Equiv.neg_apply, neg_neg, hs']
  calc
    _ = ∏ i, ∏ j ∈ Finset.Ioi i, (a j i * a i j) := by
      rw [sq, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => by rw [hs j i]
    _ = ∏ i, ∏ j ∈ ({i} : Finset (Fin d))ᶜ, a j i :=
      Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag a
    _ = (∏ j ∈ ({0} : Finset (Fin d))ᶜ, a 0 j) ^ d := by
      simp_rw [hrow]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = _ := by
      apply congrArg (fun z : M => z ^ d)
      rw [sq]
      have h : (∏ j ∈ ({0} : Finset (Fin d))ᶜ, a 0 j) =
          (∏ j : Fin d, if j < -j then a 0 j else 1) *
          (∏ j : Fin d, if -j < j then a 0 j else 1) *
          ∏ j : Fin d, if j ≠ 0 ∧ j = -j then a 0 j else 1 := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
          show ({0} : Finset (Fin d))ᶜ = Finset.univ.filter (fun j => j ≠ 0) by ext; simp,
          Finset.prod_filter]
        apply Finset.prod_congr rfl
        intro j _
        by_cases hj : j = 0
        · simp [hj]
        rcases lt_trichotomy j (-j) with h | h | h
        · simp [h, h.asymm, hj, h.ne]
        · simp [hj, h.le.not_gt, h.symm.le.not_gt, show (j = -j) = True from eq_true h]
        · simp [h, h.asymm, hj, h.ne']
      rw [h, hp]

variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E]

theorem val_norm_pow (σ : E ≃ₐ[F] E) (hσ : IsCyclicAlgebra σ d) (x : E) :
    valuation E (algebraMap F E (Algebra.norm F x)) = valuation E x ^ d := by
  rw [← prod_pow_apply_eq_norm hσ, map_prod]
  simp only [GaloisCohomology.Local.valuation_algEquiv_apply F E, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- Up to a norm and a unit, only the nontrivial self-inverse conjugate
contributes to the cyclic resultant. -/
def CyclicOppositeResultant (F E : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E]
    (d m : ℕ) [NeZero d] : Prop :=
  ∀ σ : E ≃ₐ[F] E, IsCyclicAlgebra σ d → ∀ z : GeneralLinear m E, ∃ w : E,
    valuation E (cyclicResultantProduct σ d z) ^ 2 =
      valuation E (algebraMap F E (Algebra.norm F w)) ^ 2 *
      (∏ j : Fin d, if j ≠ 0 ∧ j = -j then
        valuation E (charpolyResultant z (entrywiseAut (σ ^ j.val) m z)) else 1) ^ d

set_option maxHeartbeats 600000 in
theorem cyclicOppositeResultant [NeZero d] : CyclicOppositeResultant F E d m := by
  intro σ hσ z
  let R (i j : Fin d) := charpolyResultant (entrywiseAut (σ ^ i.val) m z) (entrywiseAut (σ ^ j.val) m z)
  let a (i j : Fin d) := valuation E (R i j)
  have hs (i j : Fin d) : a i j = a j i := by
    unfold a R
    rw [charpolyResultant_swap, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul]
  have ht (k i j : Fin d) : a (k+i) (k+j) = a i j := by
    have hpow (x : Fin d) : σ ^ (k + x).val = (σ ^ k.val) * (σ ^ x.val) := by
      change σ ^ ((k.val + x.val) % d) = _
      simpa only [hσ.2.2.2.1, pow_add] using pow_mod_orderOf σ (k.val + x.val)
    simp only [a, R, hpow, entrywiseAut_mul_apply, charpolyResultant_entrywiseAut]
    exact GaloisCohomology.Local.valuation_algEquiv_apply F E _ _
  refine ⟨∏ j : Fin d, if j < -j then R 0 j else 1, ?_⟩
  rw [val_norm_pow σ hσ]
  change valuation E (∏ i, ∏ j ∈ Finset.Ioi i, R i j) ^ 2 = _
  simp only [map_prod, apply_ite (valuation E), map_one]
  rw [cyclic_prod a hs ht, mul_pow, pow_right_comm]
  simp only [a, R, Fin.val_zero, pow_zero, entrywiseAut_one_apply]

end Langlands.KazhdanPatterson.EllipticStar
