import Langlands.Endoscopy.Weighted.LeviQuotientChart
import Langlands.Ngo.ToralRegularPointsProof

/-! # Fibres of the regular Levi quotient in ambient coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Ngo

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {D : BasedDatum} {S : Set D.I} {K : Type*} [Field K]

/-- Product over the Levi roots in the ambient character lattice, with both signs. -/
def ToralPoint.leviProduct (S : Set D.I) (X : ToralPoint D K) : K :=
  let _ := Fintype.ofFinite S
  ∏ i : S, X (D.datum.root i)

theorem ToralPoint.leviProduct_ne_zero {X : ToralPoint D K} (h : ToralRegular X) :
    ToralPoint.leviProduct S X ≠ 0 := by
  unfold leviProduct
  exact Finset.prod_ne_zero_iff.mpr fun i _ => h i

namespace LeviQuotientChart
variable {ι U V : Type*} [AddCommGroup U] [AddCommGroup V] {P : RootDatum ι U V}
  (C : LeviQuotientChart D S P) (k : Type*) [Field k] [Algebra k K]

/-- Ambient vector attached to a point of the split toral space. -/
def vector (x : toralAlgebra k U →ₐ[k] K) : ToralPoint D K :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun χ => x (toralLinear k (C.weight χ))
      map_zero' := by simp [toralLinear]
      map_add' := by intros; simp [toralLinear, TensorProduct.tmul_add] }

@[simp] theorem lift_vector (x : toralAlgebra k U →ₐ[k] K) : C.lift k (C.vector k x) = x := by
  apply toralAlgHom_ext
  intro u
  obtain ⟨χ, rfl⟩ := C.weight.surjective u
  rw [lift_linear]
  rfl

theorem point_eq {X Y : ToralPoint D K} (h : toralOrbit S X = toralOrbit S Y) :
    C.point k X = C.point k Y := by
  apply AlgHom.ext
  intro f
  exact toralValue_invariant k h ((C.invariant_iff k ((C.functions k).symm f.val)).mpr
    (by rw [AlgEquiv.apply_symm_apply]; exact f.property))

theorem point_discriminant [Finite ι] (X : ToralPoint D K) :
    C.point k X (rootDiscriminant k P) = ToralPoint.leviProduct S X := by
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite S
  change C.lift k X (rootDiscriminant k P).val = ∏ i : S, X (D.datum.root i)
  rw [rootDiscriminant_val, map_prod, ← Equiv.prod_comp C.index (fun i : S => X (D.datum.root i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [← C.root, lift_linear]

variable {k} [Finite ι] [Module.Free ℤ U] [Module.Finite ℤ U]
  [Module.Free ℤ V] [Module.Finite ℤ V] [P.IsReduced] [IsSepClosed K]
  {b : P.Base} {a : toralInvariants k P →ₐ[k] K}

/-- Lift a Levi-regular geometric point into the ambient toral space. -/
theorem exists_vector (hk : GoodCharacteristic k b) (ha : a (rootDiscriminant k P) ≠ 0) :
    ∃ X : ToralPoint D K, C.point k X = a := by
  obtain ⟨x, hx⟩ := (toralRegularPoints k ι U V P b hk K a ha).1
  exact ⟨C.vector k x, by rw [point, lift_vector, hx]⟩

/-- Regularity in the Levi suffices to identify the full fibre with one ambient Levi orbit. -/
theorem orbit_eq (hk : GoodCharacteristic k b) (ha : a (rootDiscriminant k P) ≠ 0)
    {X Y : ToralPoint D K} (hx : C.point k X = a) (hy : C.point k Y = a) :
    toralOrbit S X = toralOrbit S Y := by
  obtain ⟨w, hw, _⟩ := (toralRegularPoints k ι U V P b hk K a ha).2
    (C.lift k Y) (C.lift k X) hy hx
  have hm : w.val.weightEquiv ∈ (leviWeyl D S).map C.conjugate := by
    rw [C.weyl_image]
    exact ⟨w, rfl⟩
  obtain ⟨v, hv, he⟩ := hm
  refine toralOrbit_eq_iff.mpr ⟨v, hv, ?_⟩
  ext χ
  obtain ⟨u, rfl⟩ := v.surjective χ
  have hu := DFunLike.congr_fun hw (toralLinear k (C.weight u))
  rw [AlgHom.comp_apply, toralAction_linear, lift_linear] at hu
  change C.lift k Y (toralLinear k (w.val.weightEquiv (C.weight u))) = X u at hu
  rw [← he, conjugate_apply, lift_linear] at hu
  exact (congrArg X (v.symm_apply_apply u)).trans hu.symm

end LeviQuotientChart
end Langlands.Endoscopy.Weighted
