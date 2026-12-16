import Langlands.Ngo.ToralJacobian
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-! # Changes between homogeneous generators -/

set_option autoImplicit false
noncomputable section

open MvPolynomial
universe u v w z
namespace Langlands.Ngo

section
variable {k σ τ : Type*} [Field k] (f : MvPolynomial σ k →ₐ[k] MvPolynomial τ k)

lemma weighted_component_substitution (d : σ → ℕ)
    (h : ∀ i, IsHomogeneous (f (X i)) (d i)) (m : ℕ) (p : MvPolynomial σ k) :
    f (weightedHomogeneousComponent d m p) = homogeneousComponent m (f p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add f, map_add]
  | monomial a c =>
    have ha := isWeightedHomogeneous_monomial d a c rfl
    have hb : IsHomogeneous (f (monomial a c)) (Finsupp.weight d a) := by
      have hc : f (C c) = C c := f.commutes c
      rw [monomial_eq, map_mul, hc, Finsupp.prod, map_prod, Finsupp.weight_apply, Finsupp.sum]
      apply IsHomogeneous.C_mul
      apply IsHomogeneous.prod
      intro i _
      rw [map_pow, smul_eq_mul, mul_comm]
      exact (h i).pow _
    rw [weightedHomogeneousComponent_of_mem (w := d) (n := Finsupp.weight d a) ha,
      homogeneousComponent_of_mem (n := Finsupp.weight d a) hb]
    split <;> simp

lemma pderiv_substitution [Fintype σ] (p : MvPolynomial σ k) (j : τ) :
    pderiv j (f p) = ∑ i, f (pderiv i p) * pderiv j (f (X i)) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hc : f (C c) = C c := f.commutes c
    simp [hc]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p l hp =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, hp, map_add, add_mul,
      Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    simp [pderiv_X, Pi.single_apply, apply_ite f]

end

section
variable {k : Type*} [Field k] {n : ℕ}

lemma polynomialJacobian_substitution (f : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k)
    (p : Fin n → MvPolynomial (Fin n) k) :
    polynomialJacobian (fun i => f (p i)) =
      f (polynomialJacobian p) * polynomialJacobian (fun i => f (X i)) := by
  unfold polynomialJacobian
  rw [AlgHom.map_det, ← Matrix.det_mul]
  congr 1
  ext i j : 1
  rw [Matrix.of_apply, Matrix.mul_apply]
  exact pderiv_substitution f (p i) j

lemma polynomialJacobian_X : polynomialJacobian (X : Fin n → MvPolynomial (Fin n) k) = 1 := by
  unfold polynomialJacobian
  convert Matrix.det_one (R := MvPolynomial (Fin n) k) (n := Fin n) using 2
  ext i j : 1
  simp [Matrix.one_apply, pderiv_X, Pi.single_apply]

lemma polynomialJacobian_equiv (e : MvPolynomial (Fin n) k ≃ₐ[k] MvPolynomial (Fin n) k) :
    ∃ c : kˣ, polynomialJacobian (fun i => e (X i)) = C (c : k) := by
  have hu : IsUnit (polynomialJacobian (fun i => e (X i))) := by
    have h := polynomialJacobian_substitution e.toAlgHom (fun i => e.symm (X i))
    simp only [AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply, polynomialJacobian_X] at h
    exact isUnit_of_mul_isUnit_right (h ▸ isUnit_one)
  obtain ⟨_, ⟨c, rfl⟩, hc⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
  exact ⟨c, hc⟩

end

theorem toralGeneratorChange : ToralGeneratorChangeStatement.{u,v,w,z} := by
  intro k _ ι X Y _ _ _ _ P F G
  refine ⟨fun i => ?_, polynomialJacobian_equiv (F.change G)⟩
  let B := Module.finBasis ℤ X
  let e := toralCoordinates k B
  let f := e.toAlgHom.comp ((toralInvariants k P).val.comp F.equiv.toAlgHom)
  have hf : Function.Injective f := e.injective.comp (Subtype.val_injective.comp F.equiv.injective)
  let p := F.change G (MvPolynomial.X i)
  have hp : IsHomogeneous (f p) (G.degree i) := by
    change IsHomogeneous (e (F.equiv (F.change G (MvPolynomial.X i))).val) _
    rw [ToralGenerators.equiv_change]
    exact G.homogeneous B i
  have he : weightedHomogeneousComponent F.degree (G.degree i) p = p := by
    apply hf
    rw [weighted_component_substitution f F.degree (F.homogeneous B), homogeneousComponent_eq_self hp]
  change IsWeightedHomogeneous F.degree p (G.degree i)
  rw [← he]
  exact weightedHomogeneousComponent_isWeightedHomogeneous (G.degree i) p

end Langlands.Ngo
