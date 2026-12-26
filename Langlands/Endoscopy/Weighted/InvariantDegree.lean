import Langlands.Endoscopy.Weighted.InvariantLinearAction
import Langlands.Ngo.DeltaCodimension.RootStratumProof
import Langlands.Ngo.ToralQuotientProof

/-! # Bounding the degrees of homogeneous toral generators -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.InvariantCoordinates
open Ngo Ngo.DeltaCodimension MvPolynomial

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k]

private theorem weighted_vanish {σ A : Type*} [CommRing A] [Algebra k A]
    {d : ℕ} {w : σ → ℕ} {p : MvPolynomial σ k} (hp : IsWeightedHomogeneous w p d)
    (hd : 0 < d) (φ : MvPolynomial σ k →ₐ[k] A) (hz : ∀ i, w i ≤ d → φ (X i) = 0) :
    φ p = 0 := by
  classical
  rw [aeval_unique φ, p.as_sum, map_sum]
  apply Finset.sum_eq_zero
  intro a ha
  have hw := hp (mem_support_iff.mp ha)
  have hn : a ≠ 0 := by rintro rfl; rw [map_zero] at hw; exact hd.ne hw
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hn
  have hi' := Finsupp.mem_support_iff.mp hi
  rw [aeval_monomial, Finsupp.prod]
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero hi ?_)
  exact (congrArg (· ^ a i) (hz i ((Finsupp.le_weight_of_ne_zero' w hi').trans_eq hw))).trans
    (zero_pow hi')

private theorem homogeneous_coeff {σ τ R : Type*} [CommRing R] [Nontrivial R] [Algebra k R]
    (e : R →ₐ[k] MvPolynomial σ k) (z : τ → R) (hz : ∀ i, IsHomogeneous (e (z i)) 1)
    (s : Finset τ) (j : ℕ) :
    IsHomogeneous (e ((∏ i ∈ s, (Polynomial.X - Polynomial.C (z i))).coeff j)) (s.card - j) := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty =>
    cases j <;> simp [Polynomial.coeff_one, isHomogeneous_one, isHomogeneous_zero]
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Finset.prod_insert hi, sub_mul, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul, map_sub, map_mul]
    apply IsHomogeneous.sub
    · cases j with
      | zero => rw [Polynomial.coeff_X_mul_zero, map_zero]; exact isHomogeneous_zero _ _ _
      | succ j => rw [Polynomial.coeff_X_mul, Nat.succ_sub_succ_eq_sub]; exact ih j
    · by_cases hj : j ≤ s.card
      · rw [show s.card + 1 - j = 1 + (s.card - j) by omega]
        exact (hz i).mul (ih j)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
          rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card]; omega), map_zero, mul_zero]
        exact isHomogeneous_zero _ _ _

variable {ι U V : Type*} [AddCommGroup U] [AddCommGroup V] {P : RootDatum ι U V}
  [Module.Free ℤ U] [Module.Finite ℤ U] (T : ToralGenerators k P)
local notation "I" => Fin (Module.finrank ℤ U)

/-- The invariant coefficient of degree `j` in the orbit polynomial of a
linear form, written in homogeneous generator coordinates. -/
def orbitCoefficient [Fintype P.weylGroup] (x : U) (j : ℕ) : MvPolynomial I k :=
  T.equiv.symm ⟨_, coeff_orbitPolynomial_mem (P := P) (toralLinear k x) j⟩

theorem orbitCoefficient_weight [Fintype P.weylGroup] (x : U) (j : ℕ) :
    IsWeightedHomogeneous T.degree (orbitCoefficient T x j) (Fintype.card P.weylGroup - j) := by
  let B := Module.finBasis ℤ U
  rw [weighted_iff T B, orbitCoefficient, T.equiv.apply_symm_apply]
  simpa only [Finset.card_univ, AlgEquiv.coe_toAlgHom, orbitPolynomial] using
    homogeneous_coeff (toralCoordinates k B).toAlgHom
    (fun g : P.weylGroup => toralAction k P g (toralLinear k x))
    (fun g => by rw [toralAction_linear]; exact toralLinear_homogeneous B _) Finset.univ j

private theorem linear_mem [Fintype P.weylGroup] (Q : Ideal (toralAlgebra k U)) [Q.IsPrime]
    (hQ : ∀ i, T.degree i ≤ Fintype.card P.weylGroup → (T.equiv (X i)).val ∈ Q)
    (x : U) : toralLinear k x ∈ Q := by
  let z := toralLinear k x
  let p := orbitPolynomial (P := P) z
  have hp : p.natDegree = Fintype.card P.weylGroup := by
    simp [p, orbitPolynomial]
  let φ := (Ideal.Quotient.mkₐ k Q).comp ((toralInvariants k P).val.comp T.equiv.toAlgHom)
  have hc (j : ℕ) (hj : j < p.natDegree) : p.coeff j ∈ Q := by
    have hd : 0 < Fintype.card P.weylGroup - j := Nat.sub_pos_of_lt (hj.trans_eq hp)
    have he := weighted_vanish (orbitCoefficient_weight T x j) hd φ (by
      intro i hi
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr (hQ i (hi.trans (Nat.sub_le _ _))))
    simp only [φ, orbitCoefficient, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      AlgEquiv.apply_symm_apply] at he
    exact (Ideal.Quotient.eq_zero_iff_mem).mp he
  have he : p.eval z = 0 := eval_orbitPolynomial z
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ,
    show p.coeff p.natDegree = 1 from (orbitPolynomial_monic (P := P) z).coeff_natDegree,
    one_mul] at he
  have hsum : ∑ j ∈ Finset.range p.natDegree, p.coeff j * z ^ j ∈ Q :=
    Q.sum_mem fun j hj => Ideal.mul_mem_right _ _ (hc j (Finset.mem_range.mp hj))
  apply Ideal.IsPrime.mem_of_pow_mem (inferInstance : Q.IsPrime) p.natDegree
  rw [show toralLinear k x ^ p.natDegree = -∑ j ∈ Finset.range p.natDegree, p.coeff j * z ^ j
    from eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans he)]
  exact Q.neg_mem hsum

/-- Each homogeneous generator has degree at most the order of the Weyl group. -/
theorem degree_le_card [Finite P.weylGroup] (i : I) : T.degree i ≤ Nat.card P.weylGroup := by
  classical
  let _ := Fintype.ofFinite P.weylGroup
  rw [Nat.card_eq_fintype_card]
  by_contra! hi
  let a := (aeval (Pi.single i (1 : k))).comp T.equiv.symm.toAlgHom
  have ha (j : I) : a (T.equiv (X j)) = Pi.single (M := fun _ => k) i 1 j := by
    simp only [a, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply, aeval_X]
  have : (RingHom.ker a).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective a fun c => ⟨algebraMap k _ c, by simp⟩
  let _ := toralAlgebra_finite k U ι V P
  have hker : RingHom.ker (algebraMap (toralInvariants k P) (toralAlgebra k U)) ≤
      RingHom.ker a := by
    intro y hy
    have hz : y = 0 := Subtype.ext (show y.val = 0 from hy)
    exact hz ▸ (RingHom.ker a).zero_mem
  obtain ⟨Q, _, he⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (S := toralAlgebra k U) (RingHom.ker a) hker
  have hQ (j : I) (hj : T.degree j ≤ Fintype.card P.weylGroup) : (T.equiv (X j)).val ∈ Q := by
    change T.equiv (X j) ∈ Q.under (toralInvariants k P)
    rw [he, RingHom.mem_ker, ha, Pi.single_eq_of_ne (show j ≠ i from
      fun h => hi.not_ge (h ▸ hj))]
  let B := Module.finBasis ℤ U
  let ψ := (Ideal.Quotient.mkₐ k Q).comp (toralCoordinates k B).symm.toAlgHom
  have hz := weighted_vanish (T.homogeneous B i) (T.positive i) ψ (by
    intro j _
    simp only [ψ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, toralCoordinates_symm_X]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (linear_mem T Q hQ (B j)))
  simp only [ψ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply] at hz
  have hmem : (T.equiv (X i)).val ∈ Q := Ideal.Quotient.eq_zero_iff_mem.mp hz
  change T.equiv (X i) ∈ Q.under (toralInvariants k P) at hmem
  rw [he, RingHom.mem_ker, ha, Pi.single_eq_same] at hmem
  exact one_ne_zero hmem

end Langlands.Endoscopy.Weighted.InvariantCoordinates
