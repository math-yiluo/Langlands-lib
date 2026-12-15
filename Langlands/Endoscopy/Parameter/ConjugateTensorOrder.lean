import Langlands.Endoscopy.Parameter.OrderTransport
import Langlands.Endoscopy.Parameter.Tensor

/-! # Symmetry of the L-order for a conjugate tensor product -/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open LocalKind Langlands.LocalFactor CommonClosure

universe u v
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {m n : ℕ}
  (φ : LRep nonarchimedean (weilSubgroup F E) m)
  (χ : LRep nonarchimedean (weilSubgroup F E) n)

theorem artinOrder_tensor_comm :
    artinOrder.{u,v} F E (tensorL φ χ) = artinOrder.{u,v} F E (tensorL χ φ) := by
  let e : Fin (m*n) ≃ Fin (n*m) := finProdFinEquiv.symm.trans
    ((Equiv.prodComm (Fin m) (Fin n)).trans finProdFinEquiv)
  apply artinOrder_reindex F E _ _ e
  intro t i j
  change (tensorGL (φ.val t, χ.val t)).val i j = (tensorGL (χ.val t, φ.val t)).val (e i) (e j)
  rw [tensorGL_apply, tensorGL_apply]
  simp [e, mul_comm]

namespace QuadraticWeilLift
variable (s : QuadraticWeilLift F E)

/-- Apply the nontrivial automorphism in the Weil variable, with the Deligne variable fixed. -/
def conjugateL : LRep nonarchimedean (weilSubgroup F E) m := by
  refine ⟨φ.val.comp (s.action.toMonoidHom.prodMap (MonoidHom.id SL₂)),
    fun w => φ.property.1 (s.action w), φ.property.2.1.comp s.continuous_action, ?_⟩
  intro i j
  obtain ⟨q,hq⟩ := φ.property.2.2 i j
  refine ⟨q, fun d => ?_⟩
  change (φ.val (s.action 1,d)).val i j = _
  rw [map_one]
  exact hq d

/-- The signed order at one for a tensor with the second parameter conjugated. -/
def conjugateTensorOrder : ℤ := artinOrder.{u,v} F E (tensorL φ (s.conjugateL χ))

private theorem inner_intertwine (a w : weilSubgroup F E) (d : SL₂) :
    χ.val (a,1) * χ.val (a⁻¹ * w * a,d) = χ.val (w,d) * χ.val (a,1) := by
  rw [← map_mul, ← map_mul]
  simp [Prod.mk_mul_mk, ← mul_assoc]

theorem conjugateTensorOrder_comm :
    s.conjugateTensorOrder.{u,v} φ χ = s.conjugateTensorOrder.{u,v} χ φ := by
  unfold conjugateTensorOrder
  rw [← artinOrder_conjugate F E s.action s.norm_action (tensorL φ (s.conjugateL χ))
    (tensorL (s.conjugateL φ) (s.conjugateL (s.conjugateL χ))) (fun _ _ => rfl),
    artinOrder_tensor_comm]
  apply artinOrder_congr F E _ _ (tensorGL (χ.val (s.square,1),1))
  rintro ⟨w,d⟩
  apply tensorGL_intertwine
  · change χ.val (s.square,1) * χ.val (s.action (s.action w),d) = χ.val (w,d) * χ.val (s.square,1)
    rw [s.action_action, inner_intertwine]
  · rw [one_mul, mul_one]

theorem conjugateTensorOrder_lift (t : QuadraticWeilLift F E) :
    t.conjugateTensorOrder.{u,v} φ χ = s.conjugateTensorOrder.{u,v} φ χ := by
  obtain ⟨a,rfl⟩ := s.exists_translate t
  apply artinOrder_congr F E _ _ (tensorGL (1,χ.val (a,1)))
  rintro ⟨w,d⟩
  apply tensorGL_intertwine
  · rw [one_mul, mul_one]
  · change χ.val (a,1) * χ.val ((s.translate a).action w,d) = χ.val (s.action w,d) * χ.val (a,1)
    rw [s.translate_action, inner_intertwine]

end QuadraticWeilLift
end Langlands.Endoscopy.Parameter
