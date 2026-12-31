import Langlands.Representation.CuspidalInduction.Terminal
import Langlands.Representation.OrbitSpan
import Mathlib.Algebra.DirectSum.Module

/-! Internal direct sum over the actual support. The support may be infinite.
Each fiber is the range in the original carrier, as in §12.2. -/
noncomputable section
namespace CuspidalInduction.SeparatedFamily
universe uk
variable {κ : Type uk} [Field κ]
open Langlands
open scoped Classical
universe u v w
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
    {V : Type w} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {P : X → Module.End κ V} (s : SeparatedFamily π P)
    {x y : X}

include s

theorem active (hx : P x ≠ 0) (g : G) : P (g • x) ≠ 0 := by
  intro eq
  apply hx
  ext v
  have a := congrArg (π g⁻¹) (s.equivariant g x v).symm
  rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply,
    eq,LinearMap.zero_apply,map_zero] at a
  exact a

theorem direct_sum (hi : π.IsIrreducible) (hx : P x ≠ 0) :
    DirectSum.IsInternal (fun y : {y // P y ≠ 0} => (s.fiber y.val).toSubmodule) := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · intro a
    have kill : (⨆ (b : {y // P y ≠ 0}) (_ : b ≠ a), (s.fiber b.val).toSubmodule) ≤
        (P a.val).ker := by
      refine iSup_le fun b => iSup_le fun ne => ?_
      rintro _ ⟨v,rfl⟩
      exact LinearMap.mem_ker.mpr (s.orthogonal _ _ (fun e => ne (Subtype.ext e.symm)) v)
    apply Submodule.disjoint_def.mpr
    rintro _ ⟨v,rfl⟩ mem
    exact (s.idempotent _ _).symm.trans (LinearMap.mem_ker.mp (kill mem))
  · obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (mt LinearMap.range_eq_bot.mp hx)
    apply top_unique
    rw [← span_range_orbit_eq_top hi nv]
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    refine Submodule.mem_iSup_of_mem (⟨g • x,s.active hx g⟩ : {y // P y ≠ 0}) ?_
    change π g v ∈ LinearMap.range (P (g • x))
    rw [← s.translate]
    exact ⟨v,hv,rfl⟩

theorem transporter (hx : P x ≠ 0) (g : G) :
    (s.fiber x).toSubmodule.map (π g) = (s.fiber y).toSubmodule ↔ g • x = y := by
  change (LinearMap.range (P x)).map (π g) = LinearMap.range (P y) ↔ _
  rw [s.translate]
  refine ⟨fun eq => ?_,fun e => by rw [e]⟩
  by_contra ne
  apply s.active hx g
  ext v
  obtain ⟨w,hw⟩ := eq.le (LinearMap.mem_range_self (P (g • x)) v)
  exact (s.idempotent _ v).symm.trans ((congrArg (P (g • x)) hw.symm).trans
    (s.orthogonal _ _ ne w))

end CuspidalInduction.SeparatedFamily
