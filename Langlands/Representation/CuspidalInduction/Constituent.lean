import Langlands.Representation.CuspidalInduction.Travel
import Langlands.Representation.CuspidalInduction.Endpoints
/-! Testing operators on a single constituent inside the original carrier.
We do not need to put a topology on the carrier. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands
universe u v
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [Module κ V]
    {π : Representation κ G V} {K J : Subgroup G}
    {M : Subrepresentation (π.comp K.subtype)}

theorem atom_span (h : IsAtom M) {v : V} (hv : v ∈ M) (hn : v ≠ 0) :
    M.toSubmodule = hull π K (Submodule.span κ ({v} : Set V)) := by
  let W := Submodule.span κ ({v} : Set V)
  let S : Subrepresentation (π.comp K.subtype) :=
    ⟨hull π K W, fun g => hull.stable π K W g.val g.property⟩
  have le : S ≤ M := hull.minimal π _ W
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv))
    (fun g hg => M.apply_mem_toSubmodule ⟨g,hg⟩)
  have e : S = M := by
    by_contra he
    have mem : v ∈ S := hull.contains π K W (Submodule.subset_span (Set.mem_singleton v))
    rw [h.2 S (lt_of_le_of_ne le he)] at mem
    exact hn ((Submodule.mem_bot κ).mp mem)
  exact congrArg Subrepresentation.toSubmodule e.symm

theorem atom_visible (h : IsAtom M) {T : Module.End κ V}
    (nonzero : ∃ v ∈ M, T v ≠ 0) : SeenBy π K M.toSubmodule T := by
  intro a ha gone
  by_contra ne
  obtain ⟨v,hv,hv'⟩ := nonzero
  have kill : M.toSubmodule ≤ T.ker := by
    rw [atom_span h ha ne]
    apply Submodule.span_le.mpr
    rintro _ ⟨g,hg,w,hw,rfl⟩
    have hx : Submodule.span κ ({a} : Set V) ≤ T.ker.comap (π g) :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (gone g hg))
    exact hx hw
  exact hv' (kill hv)

/-- A U M Q factorization detects a nonzero Q-fixed vector under c.
Only U needs to act equivariantly for c, so the target group may differ. -/
theorem atom_fixed_image (h : IsAtom M) {c : Module.End κ V}
    (nonzero : ∃ v ∈ M, c v ≠ 0) (equiv : CommutesWith (π.comp J.subtype) c)
    (Q : OrbitGroup π) (fixed : ∃ v ∈ M, v ∈ fixedVectors π Q.H ∧ v ≠ 0)
    (dec : ∀ k ∈ K, ∃ u ∈ J, ∃ m ∈ K, (∀ a, a ∈ Q.H ↔ m*a*m⁻¹ ∈ Q.H) ∧
      ∃ q ∈ Q.H, u*m*q = k) :
    ∃ a ∈ M, a ∈ fixedVectors π Q.H ∧ c a ≠ 0 := by
  obtain ⟨v,hv,hq,nz⟩ := fixed
  by_contra hn
  apply nz
  apply atom_visible h nonzero v hv
  intro k hk
  obtain ⟨u,hu,m,hm,norm,q,mem,rfl⟩ := dec k hk
  have ev : π m v ∈ fixedVectors π Q.H := by
    have a := Q.transport Q m norm v
    rw [Q.id hq] at a
    exact a ▸ Q.fixed (π m v)
  have kill : c (π m v) = 0 :=
    by_contra fun ne => hn ⟨π m v,M.apply_mem_toSubmodule ⟨m,hm⟩ hv,ev,ne⟩
  rw [map_mul,Module.End.mul_apply,show π q v = v from hq ⟨q,mem⟩,
    map_mul,Module.End.mul_apply,show c (π u (π m v)) = π u (c (π m v)) from
      equiv ⟨u,hu⟩ _,kill,map_zero]

theorem atom_inject (h : IsAtom M) (U : OrbitGroup π) (Q : Subgroup G)
    (fixed : ∃ w ∈ M, w ∈ fixedVectors π U.H ∧ w ≠ 0)
    (dec : ∀ k ∈ K, ∃ u ∈ U.H, ∃ m, (∀ a, a ∈ U.H ↔ m*a*m⁻¹ ∈ U.H) ∧
      ∃ q ∈ Q, u*m*q = k) :
    FaithfulOn U.avg (M.toSubmodule ⊓ fixedVectors π Q) := by
  obtain ⟨w,hw,hu,ne⟩ := fixed
  have hit : ∃ w ∈ M, U.avg w ≠ 0 := ⟨w,hw,by rwa [U.id hu]⟩
  intro v hv kill
  apply atom_visible h hit _ hv.1
  intro k hk
  obtain ⟨u,hU,m,norm,q,hq,rfl⟩ := dec k hk
  rw [map_mul,Module.End.mul_apply,show π q v = v from hv.2 ⟨q,hq⟩,map_mul,
    Module.End.mul_apply,U.right hU,U.transport U m norm,kill,map_zero]

end CuspidalInduction
