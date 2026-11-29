import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Characters of order `p` of finite `p`-groups and of pro-`p` groups

A proper subgroup of a finite `p`-group lies in the kernel of a surjective homomorphism to
`Multiplicative (ZMod p)`; in a compact, Hausdorff, zero-dimensional group whose open normal
quotients are `p`-groups, the same holds for proper closed subgroups, with a character with open
kernel. Also: homomorphisms with open kernel are locally constant.
-/

namespace Langlands.ProP

open scoped Pointwise

section OpenKernel

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A homomorphism whose kernel is open is locally constant. -/
theorem isLocallyConstant_of_isOpen_ker {A : Type*} [Group A] (ψ : G →* A)
    (hψ : IsOpen (ψ.ker : Set G)) : IsLocallyConstant ψ := by
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro a
  by_cases ha : ∃ g, ψ g = a
  · obtain ⟨g, rfl⟩ := ha
    have : (ψ ⁻¹' {ψ g}) = (fun x => g⁻¹ * x) ⁻¹' (ψ.ker : Set G) := by
      ext x
      change ψ x = ψ g ↔ ψ (g⁻¹ * x) = 1
      rw [map_mul, map_inv, inv_mul_eq_one, eq_comm]
    rw [this]
    exact hψ.preimage (continuous_const.mul continuous_id)
  · push Not at ha
    have : ψ ⁻¹' {a} = ∅ := by
      ext x
      simp [ha x]
    rw [this]
    exact isOpen_empty

/-- A homomorphism with open kernel to a topological space is continuous. -/
theorem continuous_of_isOpen_ker {A : Type*} [Group A] [TopologicalSpace A] (ψ : G →* A)
    (hψ : IsOpen (ψ.ker : Set G)) : Continuous ψ :=
  (isLocallyConstant_of_isOpen_ker ψ hψ).continuous

omit [IsTopologicalGroup G] in
/-- A continuous homomorphism to a discrete group has open kernel. -/
theorem isOpen_ker_of_continuous {A : Type*} [Group A] [TopologicalSpace A] [DiscreteTopology A]
    (ψ : G →* A) (hψ : Continuous ψ) : IsOpen (ψ.ker : Set G) := by
  have : (ψ.ker : Set G) = ψ ⁻¹' {1} := by
    ext g
    simp [MonoidHom.mem_ker]
  rw [this]
  exact (isOpen_discrete _).preimage hψ

end OpenKernel

section Finite

variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
/-- `Multiplicative (ZMod p)` has `p` elements. -/
theorem nat_card_multiplicative_zmod : Nat.card (Multiplicative (ZMod p)) = p := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- A proper subgroup of a finite `p`-group lies in the kernel of a surjective homomorphism to
`Multiplicative (ZMod p)`. -/
theorem exists_surjective_le_ker {Q : Type*} [Group Q] [Finite Q] (hQ : IsPGroup p Q)
    {S : Subgroup Q} (hS : S ≠ ⊤) :
    ∃ χ : Q →* Multiplicative (ZMod p), Function.Surjective χ ∧ S ≤ χ.ker := by
  obtain ⟨M, hM, hSM⟩ := (eq_top_or_exists_le_coatom S).resolve_left hS
  have := hQ.isNilpotent
  have : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M
    Group.normalizerCondition_of_isNilpotent hM
  have hidx : M.index = p := hQ.isCoatom_iff_index_eq_prime.mp hM
  have hcard : Nat.card (Q ⧸ M) = p := by rw [← Subgroup.index_eq_card]; exact hidx
  let e : Q ⧸ M ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq hcard nat_card_multiplicative_zmod
  refine ⟨e.toMonoidHom.comp (QuotientGroup.mk' M), ?_, ?_⟩
  · exact e.surjective.comp (QuotientGroup.mk'_surjective M)
  · intro x hx
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      (QuotientGroup.eq_one_iff x).mpr (hSM hx), map_one]

end Finite

section Profinite

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [ZeroDimensionalSpace G]

/-- In a compact zero-dimensional group, an element outside a closed subgroup `S` lies outside
`N ⊔ S` for some open normal subgroup `N`. -/
theorem exists_openNormalSubgroup_notMem_sup {S : Subgroup G} (hS : IsClosed (S : Set G))
    {g : G} (hg : g ∉ S) : ∃ N : OpenNormalSubgroup G, g ∉ N.toSubgroup ⊔ S := by
  let U : Set G := (g • (S : Set G))ᶜ
  have UOpen : IsOpen U := ((Homeomorph.mulLeft g).isClosedMap _ hS).isOpen_compl
  have einU : 1 ∈ U := by
    refine Set.mem_compl (fun ⟨l, hl, (hgl : g * l = 1)⟩ ↦ ?_)
    rw [← inv_eq_iff_mul_eq_one] at hgl
    exact hg <| inv_mem_iff.mp (hgl ▸ hl)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one UOpen einU
  refine ⟨N, fun hg' => ?_⟩
  rcases Subgroup.mem_sup_of_normal_left.mp hg' with ⟨y, hy, z, hz, hyz⟩
  rw [← eq_mul_inv_iff_mul_eq] at hyz
  exact hN (hyz ▸ hy) <| mem_leftCoset g (inv_mem_iff.mpr hz)

variable {p : ℕ} [Fact p.Prime]

/-- In a compact zero-dimensional group whose open normal quotients are `p`-groups, a proper
closed subgroup lies in the kernel of a nontrivial homomorphism to `Multiplicative (ZMod p)` with
open kernel. -/
theorem exists_ne_one_le_ker (hG : ∀ U : OpenNormalSubgroup G, IsPGroup p (G ⧸ U.toSubgroup))
    {S : Subgroup G} (hS : IsClosed (S : Set G)) (hne : S ≠ ⊤) :
    ∃ χ : G →* Multiplicative (ZMod p), χ ≠ 1 ∧ IsOpen (χ.ker : Set G) ∧ S ≤ χ.ker := by
  obtain ⟨g, hg⟩ : ∃ g, g ∉ S := by
    by_contra h
    push Not at h
    exact hne (eq_top_iff.mpr fun x _ => h x)
  obtain ⟨N, hN⟩ := exists_openNormalSubgroup_notMem_sup hS hg
  let S' : Subgroup (G ⧸ N.toSubgroup) := (N.toSubgroup ⊔ S).map (QuotientGroup.mk' N.toSubgroup)
  have hS' : S' ≠ ⊤ := by
    intro htop
    have : (QuotientGroup.mk' N.toSubgroup g) ∈ S' := htop ▸ Subgroup.mem_top _
    obtain ⟨y, hy, hyg⟩ := Subgroup.mem_map.mp this
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at hyg
    exact hN (by
      have := Subgroup.mul_mem _ hy (Subgroup.mem_sup_left (S := N.toSubgroup) (T := S) hyg)
      simpa using this)
  obtain ⟨χ, hχ, hSχ⟩ := exists_surjective_le_ker (hG N) hS'
  refine ⟨χ.comp (QuotientGroup.mk' N.toSubgroup), ?_, ?_, ?_⟩
  · intro h1
    obtain ⟨q, hq⟩ := hχ (Multiplicative.ofAdd 1)
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N.toSubgroup q
    have := DFunLike.congr_fun h1 x
    rw [MonoidHom.comp_apply, hq, MonoidHom.one_apply] at this
    rw [← ofAdd_zero] at this
    exact one_ne_zero (Multiplicative.ofAdd.injective this)
  · refine Subgroup.isOpen_mono (H₁ := N.toSubgroup) ?_ N.isOpen
    intro x hx
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      (QuotientGroup.eq_one_iff x).mpr hx, map_one]
  · intro x hx
    exact hSχ (Subgroup.mem_map_of_mem _ (Subgroup.mem_sup_right hx))

end Profinite

end Langlands.ProP
