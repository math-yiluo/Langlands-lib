import Langlands.Ngo.ToralWeylEquiv
import Mathlib.GroupTheory.SemidirectProduct

/-! # Weyl action and pointed monodromy on the root datum -/

set_option autoImplicit false
noncomputable section

namespace Langlands.Ngo

variable {ι X Y D : Type*} [AddCommGroup X] [AddCommGroup Y] [Group D]
  {P : RootDatum ι X Y} (a : D →* P.Aut)

/-- Action on the Weyl group induced by a group acting on the root datum. -/
def weylAction : D →* MulAut P.weylGroup :=
  MonoidHom.mk' (fun d => toralWeylEquiv (a d)) (by
    intro d e
    rw [map_mul]
    exact toralWeylEquiv_comp (a e) (a d))

theorem weylAction_val (d : D) (w : P.weylGroup) :
    (weylAction a d w).val = a d * w.val * (a d)⁻¹ := rfl

/-- The action of the semidirect product on the root datum sends `(w,d)` to `w * a d`. -/
def weylLift : P.weylGroup ⋊[weylAction a] D →* P.Aut :=
  SemidirectProduct.lift P.weylGroup.subtype a (by
    intro d
    exact MonoidHom.ext (weylAction_val a d))

theorem weylLift_apply (x : P.weylGroup ⋊[weylAction a] D) :
    weylLift a x = x.left.val * a x.right := rfl

end Langlands.Ngo
