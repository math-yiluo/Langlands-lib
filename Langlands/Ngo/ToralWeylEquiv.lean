import Mathlib.LinearAlgebra.RootSystem.WeylGroup

/-! # Transporting the Weyl group by a root datum isomorphism -/

set_option autoImplicit false
noncomputable section

namespace Langlands.Ngo

variable {ι ι' ι'' X X' X'' Y Y' Y'' : Type*}
  [AddCommGroup X] [AddCommGroup X'] [AddCommGroup X'']
  [AddCommGroup Y] [AddCommGroup Y'] [AddCommGroup Y'']
  {P : RootDatum ι X Y} {Q : RootDatum ι' X' Y'} {R : RootDatum ι'' X'' Y''}
  (e : RootPairing.Equiv P Q)

private def conjugateAut : P.Aut →* Q.Aut where
  toFun w := e.comp (w.comp e.symm)
  map_one' := by
    apply RootPairing.Equiv.weightHom_injective Q
    ext y
    exact e.weightEquiv.apply_symm_apply y
  map_mul' w v := by
    apply RootPairing.Equiv.weightHom_injective Q
    ext y
    change e.weightEquiv (w.weightEquiv (v.weightEquiv (e.weightEquiv.symm y))) =
      e.weightEquiv (w.weightEquiv (e.weightEquiv.symm
        (e.weightEquiv (v.weightEquiv (e.weightEquiv.symm y)))))
    rw [LinearEquiv.symm_apply_apply]

private theorem conjugateAut_mem {w : P.Aut} (hw : w ∈ P.weylGroup) :
    conjugateAut e w ∈ Q.weylGroup := by
  induction hw using RootPairing.weylGroup.induction with
  | mem i =>
    have h : conjugateAut e (RootPairing.Equiv.reflection P i) =
        RootPairing.Equiv.reflection Q (e.indexEquiv i) := by
      apply RootPairing.Equiv.weightHom_injective Q
      ext y
      change e.weightEquiv (P.reflection i (e.weightEquiv.symm y)) =
        Q.reflection (e.indexEquiv i) y
      rw [e.weightEquiv_reflection, LinearEquiv.apply_symm_apply]
    rw [h]
    exact Q.reflection_mem_weylGroup _
  | one => rw [map_one]; exact one_mem _
  | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb

/-- The Weyl group isomorphism given by conjugation along an isomorphism of root data. -/
def toralWeylEquiv : P.weylGroup ≃* Q.weylGroup where
  toFun w := ⟨conjugateAut e w, conjugateAut_mem e w.property⟩
  invFun w := ⟨conjugateAut e.symm w, conjugateAut_mem e.symm w.property⟩
  left_inv w := by
    apply Subtype.ext
    apply RootPairing.Equiv.weightHom_injective P
    ext x
    change e.symm.weightEquiv (e.weightEquiv (w.val.weightEquiv
      (e.weightEquiv.symm (e.symm.weightEquiv.symm x)))) = w.val.weightEquiv x
    rw [show e.symm.weightEquiv = e.weightEquiv.symm by ext; rfl,
      LinearEquiv.symm_symm, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  right_inv w := by
    apply Subtype.ext
    apply RootPairing.Equiv.weightHom_injective Q
    ext y
    change e.weightEquiv (e.symm.weightEquiv (w.val.weightEquiv
      (e.symm.weightEquiv.symm (e.weightEquiv.symm y)))) = w.val.weightEquiv y
    rw [show e.symm.weightEquiv = e.weightEquiv.symm by ext; rfl,
      LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  map_mul' w v := Subtype.ext (map_mul (conjugateAut e) w.val v.val)

theorem toralWeylEquiv_smul (w : P.weylGroup) (x : X) :
    toralWeylEquiv e w • e.weightEquiv x = e.weightEquiv (w • x) := by
  change e.weightEquiv (w.val.weightEquiv (e.weightEquiv.symm (e.weightEquiv x))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem toralWeylEquiv_comp (f : RootPairing.Equiv Q R) :
    toralWeylEquiv (f.comp e) = (toralWeylEquiv e).trans (toralWeylEquiv f) := by
  apply MulEquiv.ext
  intro w
  apply Subtype.ext
  apply RootPairing.Equiv.weightHom_injective R
  ext z
  obtain ⟨y, rfl⟩ := f.weightEquiv.surjective z
  obtain ⟨x, rfl⟩ := e.weightEquiv.surjective y
  change toralWeylEquiv (f.comp e) w • (f.comp e).weightEquiv x =
    toralWeylEquiv f (toralWeylEquiv e w) • f.weightEquiv (e.weightEquiv x)
  rw [toralWeylEquiv_smul, toralWeylEquiv_smul, toralWeylEquiv_smul]
  rfl

end Langlands.Ngo
