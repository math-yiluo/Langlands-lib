import Langlands.Endoscopy.Parameter.ParityComparisonStatement

/-! # Independence of conjugate self-duality and parity from the lift -/

namespace Langlands.Endoscopy.Parameter

open Matrix

universe u

variable {Γ : Type u} [Group Γ] {N : ℕ} {D : ConjugationData Γ}
    {ρ : Γ →* GL (Fin N) ℂ} {ε : ℂ}

private lemma changeLift_cancel (D : ConjugationData Γ) (a : Γ) :
    (D.changeLift a).changeLift a⁻¹ = D := by
  cases D with
  | mk c d fixed twice =>
    unfold ConjugationData.changeLift
    congr 1
    · apply MulEquiv.ext
      intro g
      simp only [MulEquiv.trans_apply, MulAut.conj_apply]
      group
    · change d * c a * a * (a⁻¹ * c a⁻¹ * (a⁻¹)⁻¹) * a⁻¹ = d
      rw [map_inv]
      group

private lemma changeLift_conj (D : ConjugationData Γ) (a g : Γ) :
    a * (D.changeLift a).c g = D.c g * a := by
  simp [ConjugationData.changeLift, mul_assoc]

private lemma duality_changeLift (a : Γ) (h : IsConjugateSelfDual D ρ) :
    IsConjugateSelfDual (D.changeLift a) ρ := by
  obtain ⟨A, hA⟩ := h
  have ht : IsUnit (ρ a).valᵀ := (isUnit_transpose _).mpr (ρ a).isUnit
  refine ⟨ht.unit * A, fun g => ?_⟩
  have hc := changeLift_conj D a g⁻¹
  rw [map_inv, map_inv] at hc
  change (ρ a).valᵀ * A.val * (ρ g).val =
    _ * ((ρ a).valᵀ * A.val)
  rw [Matrix.mul_assoc, hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← transpose_mul, ← transpose_mul, ← Units.val_mul, ← Units.val_mul,
    ← map_inv ρ, ← map_inv ρ, ← map_mul, ← map_mul, hc]

private lemma parity_changeLift (a : Γ) (h : HasParity D ρ ε) :
    HasParity (D.changeLift a) ρ ε := by
  obtain ⟨hs, B, ⟨hnd, hinv⟩, hsym⟩ := h
  refine ⟨hs, LinearMap.comp B (ρ a).val.mulVecLin, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro x hx
    apply mulVec_injective_of_isUnit (ρ a).isUnit
    rw [mulVec_zero]
    exact hnd.1 _ hx
  · intro y hy
    refine hnd.2 y fun x => ?_
    obtain ⟨z, rfl⟩ := mulVec_surjective_iff_isUnit.mpr (ρ a).isUnit x
    exact hy z
  · intro g x y
    simp only [LinearMap.comp_apply, mulVecLin_apply, mulVec_mulVec,
      ← Units.val_mul, ← map_mul, changeLift_conj]
    simpa only [mulVec_mulVec, ← Units.val_mul, ← map_mul] using
      hinv g ((ρ a).val *ᵥ x) y
  · intro x y
    let b := D.d * D.c a * D.d⁻¹
    have hb : D.c b = a := by
      simp only [b, map_mul, map_inv, D.fixed, D.twice]
      group
    have hd : b * (D.d * a) = (D.changeLift a).d := by
      change (D.d * D.c a * D.d⁻¹) * (D.d * a) = D.d * D.c a * a
      group
    simp only [LinearMap.comp_apply, mulVecLin_apply]
    rw [hsym]
    congr 1
    have hi := hinv b y ((ρ D.d).val *ᵥ ((ρ a).val *ᵥ x))
    rw [hb, mulVec_mulVec x, ← Units.val_mul, ← map_mul, mulVec_mulVec,
      ← Units.val_mul, ← map_mul, hd] at hi
    rw [mulVec_mulVec x, ← Units.val_mul, ← map_mul]
    exact hi.symm

/-- Right translation of the lift preserves conjugate self-duality and every parity. -/
theorem parityChangeLift : ParityChangeLiftStatement.{u} := by
  intro Γ _ D N ρ a
  refine ⟨⟨fun h => ?_, duality_changeLift a⟩, fun ε => ⟨fun h => ?_, parity_changeLift a⟩⟩
  · simpa only [changeLift_cancel] using duality_changeLift a⁻¹ h
  · simpa only [changeLift_cancel] using parity_changeLift a⁻¹ h

end Langlands.Endoscopy.Parameter
