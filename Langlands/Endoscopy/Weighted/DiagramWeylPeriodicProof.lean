import Langlands.Endoscopy.Weighted.DiagramWeylPeriodic
import Langlands.Endoscopy.Weighted.GeometricWeylTorsionProof
import Langlands.Endoscopy.Weighted.DiagramWeylCompletedProof

/-! # Periodic integral representatives of a Weyl action: proof -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme LocalGalois.Separable

universe u

namespace DiagramWeylPeriodicProof

open UnramifiedUnitLangProof

variable {Γ R : Type*} [Group Γ] [Group R] [MulDistribMulAction Γ R]

/-- The normalizer of a subgroup stable under a group action is stable under that action. -/
theorem smul_mem_normalizer {S : Subgroup R} (hS : ∀ (g : Γ) (x : R), x ∈ S → g • x ∈ S)
    (g : Γ) {y : R} (hy : y ∈ Subgroup.normalizer (S : Set R)) : g • y ∈ Subgroup.normalizer (S : Set R) := by
  rw [Subgroup.mem_normalizer_iff] at hy ⊢
  have key : ∀ x : R, x ∈ S ↔ g • x ∈ S := fun x =>
    ⟨hS g x, fun hx => by simpa using hS g⁻¹ _ hx⟩
  intro h
  obtain ⟨h', rfl⟩ : ∃ h' : R, g • h' = h := ⟨g⁻¹ • h, smul_inv_smul g h⟩
  rw [← key, hy h', key, smul_mul', smul_mul', smul_inv']

/-- If `g ^ p` fixes `a`, the twisted products of `a` of length a multiple of `p` are the powers
of the one of length `p`. -/
theorem twistedProduct_mul_eq_pow {g : Γ} {a : R} {p : ℕ} (ha : g ^ p • a = a) (k : ℕ) :
    twistedProduct g a (p * k) = twistedProduct g a p ^ k := by
  have hfix : ∀ m, g ^ p • twistedProduct g a m = twistedProduct g a m := by
    intro m
    have h := map_twistedProduct (MulDistribMulAction.toMonoidHom R (g ^ p)) (σ := g) (σ' := g)
      (fun x => by
        simp only [MulDistribMulAction.toMonoidHom_apply, smul_smul, ← pow_succ, ← pow_succ'])
      a m
    simp only [MulDistribMulAction.toMonoidHom_apply, ha] at h
    exact h
  induction k with
  | zero => simp [twistedProduct_zero]
  | succ k ih =>
    rw [show p * (k + 1) = p + p * k by ring, twistedProduct_add, hfix, ih, pow_succ]

end DiagramWeylPeriodicProof

open DiagramWeylPeriodicProof UnramifiedUnitLangProof

/-- Periodic integral representatives of a Weyl action: a power of the Frobenius product of the
normalizing point lies in the torus (`geometricWeylTorsion`), and the completed Lang equation
then corrects the point (`diagramWeylCompleted`). -/
theorem diagramWeylPeriodic : DiagramWeylPeriodicStatement.{u} := by
  intro F _ _ _ _ _ σ A H hH M hM T t ht Q hQ U n hn hnU
  have : IsAffineHom H.X.hom := hH.isAffineHom
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have : Smooth H.X.hom := hH.smooth
  -- A period of `n` under the Frobenius.
  obtain ⟨p, hp, hpn⟩ : ∃ p : ℕ, 0 < p ∧ σ ^ p • n = n := by
    obtain ⟨E, hEfin, hEgal, -, hnE⟩ := exists_finite_definedOver M hn
    refine ⟨Nat.card (E ≃ₐ[F] E), Nat.card_pos, ?_⟩
    have h1 : σ.restrictNormal E ^ Nat.card (E ≃ₐ[F] E) =
        (1 : SeparableClosure F ≃ₐ[F] SeparableClosure F).restrictNormal E :=
      pow_card_eq_one'.trans (map_one (AlgEquiv.restrictNormalHom E)).symm
    rw [smul_eq_smul_of_definedOver hnE (pow_apply_eq_of_restrictNormal_pow_eq h1), one_smul]
  -- The torus points are stable under the Galois action, hence so is their normalizer.
  have hUstab : ∀ (g : SeparableClosure F ≃ₐ[F] SeparableClosure F) x, x ∈ U → g • x ∈ U := by
    rintro g _ ⟨x, rfl⟩
    exact ⟨g • x, DiagramWeylCompletedProof.affinePointsTarget_smul t g x⟩
  have hnN : n ∈ Subgroup.normalizer (U : Set (H.affinePoints A)) := Subgroup.mem_normalizer_iff_map_conj_eq.mpr hnU
  -- The Frobenius product of length `p` normalizes the torus points.
  have hyN : twistedProduct σ n⁻¹ p ∈ Subgroup.normalizer (U : Set (H.affinePoints A)) :=
    twistedProduct_mem _ (fun x hx => smul_mem_normalizer hUstab σ hx) (inv_mem hnN) p
  obtain ⟨k, hk, hyk⟩ := geometricWeylTorsion F H hH T t ht (twistedProduct σ n⁻¹ p)
    (Subgroup.mem_normalizer_iff_map_conj_eq.mp hyN)
  -- Its `k`-th power is the Frobenius product of length `p * k`.
  have hpow : twistedProduct σ n⁻¹ (p * k) = twistedProduct σ n⁻¹ p ^ k :=
    twistedProduct_mul_eq_pow (by rw [smul_inv', hpn]) k
  refine diagramWeylCompleted F H hH M hM T t ht Q hQ n hn hnU (p * k) (Nat.mul_pos hp hk) ?_
  change twistedProduct σ n⁻¹ (p * k) ∈ U
  rw [hpow]
  exact hyk

end Langlands.Endoscopy.Weighted
