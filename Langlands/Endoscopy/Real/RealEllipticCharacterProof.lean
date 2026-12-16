import Langlands.Endoscopy.Real.RealEllipticCharacterStatement

/-! # Matching compact elliptic characters on opposite components -/

namespace Langlands.Endoscopy.Real

universe u

/-- Descend the label to the component group and extend the shifted torus
character by that component character. The norm identity determines this map. -/
theorem realEllipticCharacter : RealEllipticCharacterStatement.{u} := by
  intro C _ q hq m k
  let labels : ComponentExtension q 1 ≃ {ρ : C →* ℂˣ // q.ker ≤ ρ.ker} :=
    Equiv.subtypeEquivRight fun ρ =>
      MonoidHom.domRestrict_eq_one_iff (f := ρ) (s := q.ker)
  let descend := labels.trans (q.liftOfSurjective (G₃ := ℂˣ) hq)
  let E := descend.trans (ellipticExtensions (stableWeight k - torusRho m) rfl)
  have component (ρ : ComponentExtension q 1) (s : C) : (E ρ).component (q s) = ρ.val s := by
    change (E.symm (E ρ)).val s = ρ.val s
    rw [E.symm_apply_apply]
  refine ⟨E, ?_, ?_⟩
  · intro ρ s z
    unfold shiftedSection
    rw [← ellipticCharacter_pullback, EllipticExtension.evaluate, map_inv, component,
      mul_comm (ellipticCharacter _ _), ← mul_assoc, mul_inv_cancel, one_mul]
  · intro F hF
    apply Equiv.ext
    intro ρ
    apply E.symm.injective
    rw [E.symm_apply_apply]
    exact Subtype.ext (MonoidHom.ext (hF.component ρ))

end Langlands.Endoscopy.Real
