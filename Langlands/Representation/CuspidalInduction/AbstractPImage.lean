import Langlands.Representation.CuspidalInduction.ProPPowers
import Mathlib.Data.Nat.Factorization.Basic

/-! A pro-p group admits roots of every order prime to p.
Its finite abstract quotients are p-groups, with no continuity premise. -/
noncomputable section
namespace CuspidalInduction.Cover
open Langlands.Cohomology
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {H : Subgroup G} {p : ℕ}

theorem proP_roots (h : IsProPSubgroup p H) (d : ℕ) (hd : Nat.Coprime p d) :
    Function.Surjective (fun a : H => a ^ d) := by
  let _ := h.compactSpace
  let _ := h.totallyDisconnectedSpace
  intro x
  let S := Set.range (fun a : H => a ^ d)
  have closed : IsClosed S := (isCompact_range (continuous_id.pow d)).isClosed
  suffices x ∈ closure S by rwa [closed.closure_eq] at this
  refine mem_closure_iff.mpr ?_
  intro U ho hx
  have op : IsOpen ((fun y : H => x * y) ⁻¹' U) :=
    ho.preimage (continuous_const.mul continuous_id)
  obtain ⟨N,sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one op (by simpa)
  let f := QuotientGroup.mk' N.toSubgroup
  obtain ⟨y,hy⟩ := ((h.isPGroup N).powEquiv hd).surjective (f x)
  obtain ⟨z,rfl⟩ := QuotientGroup.mk'_surjective N.toSubgroup y
  have e : f x = f (z ^ d) := by rw [map_pow]; exact hy.symm
  have m : x⁻¹ * z ^ d ∈ N.toSubgroup := QuotientGroup.eq.mp e
  have u : x * (x⁻¹ * z ^ d) ∈ U := sub m
  exact ⟨z ^ d,by simpa using u,z,rfl⟩

variable {A : Type*} [Group A] [Finite A]

theorem finite_of_roots (hp : p.Prime)
    (roots : ∀ d : ℕ, Nat.Coprime p d → Function.Surjective (fun a : A => a ^ d)) :
    IsPGroup p A := by
  obtain ⟨k,d,hd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Nat.card_pos (α := A)).ne' p hp.ne_one
  intro a
  obtain ⟨b,rfl⟩ := roots d (hp.coprime_iff_not_dvd.mpr hd) a
  refine ⟨k,?_⟩
  change (b ^ d) ^ p ^ k = 1
  rw [← pow_mul,mul_comm,← eq]
  exact pow_card_eq_one'

theorem proP_abstract (h : IsProPSubgroup p H) (f : H →* A)
    (sur : Function.Surjective f) : IsPGroup p A := by
  apply finite_of_roots h.prime
  intro d hd a
  obtain ⟨x,rfl⟩ := sur a
  obtain ⟨y,rfl⟩ := proP_roots h d hd x
  exact ⟨f y,(map_pow f y d).symm⟩

end CuspidalInduction.Cover
