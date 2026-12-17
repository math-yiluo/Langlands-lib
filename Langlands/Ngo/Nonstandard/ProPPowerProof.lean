import Langlands.Ngo.Nonstandard.ProPIsogeny

/-! # Prime-to-p powers on a pro-p subgroup -/

open Langlands.Cohomology

namespace Langlands.Ngo.Nonstandard

universe u

/-- The images in the open normal quotients detect membership in a closed set. -/
private lemma mem_closed_of_mem_quotients {K : Type u} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [TotallyDisconnectedSpace K] [T2Space K]
    {s : Set K} (hs : IsClosed s) (x : K)
    (h : ∀ N : OpenNormalSubgroup K, ∃ y ∈ s,
      QuotientGroup.mk' N.toSubgroup x = QuotientGroup.mk' N.toSubgroup y) : x ∈ s := by
  by_contra hx
  have ho : IsOpen ((fun z => x * z) ⁻¹' sᶜ) :=
    hs.isOpen_compl.preimage (continuous_const.mul continuous_id)
  have h1 : (1 : K) ∈ (fun z => x * z) ⁻¹' sᶜ := by simpa using hx
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho h1
  obtain ⟨y, hy, he⟩ := h N
  have hxy : x⁻¹ * y ∈ N.toSubgroup := QuotientGroup.eq.mp he
  have hn : x * (x⁻¹ * y) ∉ s := hN hxy
  exact hn (by rwa [mul_inv_cancel_left])

/-- The power function for an exponent coprime to `p` permutes the elements of `U`. -/
theorem proPPower {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] (U : Subgroup G) (p n : ℕ) : ProPPowerStatement U p n := by
  intro hU hn
  have := hU.compactSpace
  have := hU.totallyDisconnectedSpace
  refine ⟨fun x hx => U.pow_mem hx n, ?_, ?_⟩
  · intro x hx y hy hxy
    let a : U := ⟨x, hx⟩
    let b : U := ⟨y, hy⟩
    have hab : a ^ n = b ^ n := Subtype.ext hxy
    have he : a ∈ ({b} : Set U) := by
      apply mem_closed_of_mem_quotients isClosed_singleton
      intro N
      refine ⟨b, rfl, ((hU.isPGroup N).powEquiv hn).injective ?_⟩
      simp only [IsPGroup.powEquiv_apply, ← map_pow, hab]
    exact congrArg Subtype.val (show a = b from he)
  · intro x hx
    have hc : IsClosed (Set.range (fun a : U => a ^ n)) :=
      (isCompact_range (continuous_id.pow n)).isClosed
    have hr : (⟨x, hx⟩ : U) ∈ Set.range (fun a : U => a ^ n) := by
      apply mem_closed_of_mem_quotients hc
      intro N
      obtain ⟨q, hq⟩ := ((hU.isPGroup N).powEquiv hn).surjective
        (QuotientGroup.mk' N.toSubgroup ⟨x, hx⟩)
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N.toSubgroup q
      refine ⟨y ^ n, ⟨y, rfl⟩, ?_⟩
      rw [map_pow]
      exact hq.symm
    obtain ⟨y, hy⟩ := hr
    exact ⟨y, y.property, congrArg Subtype.val hy⟩

end Langlands.Ngo.Nonstandard
