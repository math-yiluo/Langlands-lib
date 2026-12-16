import Langlands.Ngo.Hitchin.LineTwist
import Langlands.GroupScheme.SchemeAction
import Langlands.GroupScheme.Multiplicative

/-! # A multiplicative group action as a dilation for line bundle twists -/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Hitchin.Dilation

universe u
variable {S : Scheme.{u}} {C C' : Over S} (α : SchemeAction (Gm S).toGrp C)

/-- Evaluate the group scheme action at the point corresponding to a unit. -/
def ofGm : Dilation C where
  act {T} r x := α.act ((Gm.pointsEquiv S T).symm r) x
  act_one x := by rw [map_one, SchemeAction.act_one]
  act_mul r s x := by rw [map_mul, SchemeAction.act_mul]
  naturality {T U} f r x := by
    rw [SchemeAction.naturality]
    have h : f ≫ (Gm.pointsEquiv S T).symm r =
        (Gm.pointsEquiv S U).symm (Units.map f.left.appTop.hom.toMonoidHom r) := by
      apply (Gm.pointsEquiv S U).injective
      rw [Gm.pointsEquiv_naturality, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    rw [h]

theorem ofGm_act {T : Over S} (r : Γ(T.left, ⊤)ˣ) (x : T ⟶ C) :
    (ofGm α).act r x = α.act ((Gm.pointsEquiv S T).symm r) x := rfl

theorem ofGm_equivariant_iff (β : SchemeAction (Gm S).toGrp C') (p : C ⟶ C') :
    (ofGm α).Equivariant (ofGm β) p ↔
      ∀ {T : Over S} (t : T ⟶ (Gm S).X) (x : T ⟶ C), α.act t x ≫ p = β.act t (x ≫ p) := by
  constructor
  · intro h T t x
    simpa only [ofGm_act, MulEquiv.symm_apply_apply] using h (Gm.pointsEquiv S T t) x
  · intro h T r x
    exact h ((Gm.pointsEquiv S T).symm r) x

end Langlands.Ngo.Hitchin.Dilation
