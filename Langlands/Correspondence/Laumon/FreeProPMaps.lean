import Langlands.Correspondence.Laumon.FreeProPLifting
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Detecting isomorphisms of free pro-`p` groups by characters

A continuous homomorphism `φ : G₁ → G₂` of free pro-`p` groups is surjective if and only if
precomposition with `φ` is injective on continuous `𝔽_p`-characters, and bijective if and only if
precomposition is bijective (Katz 1986, (2.3.7), p. 96, after Shatz, Chapter III,
Proposition 23).
-/

noncomputable section

namespace Langlands.Henniart.Laumon

open Topology

universe u

section Image

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]

/-- Under a continuous surjective homomorphism from a compact group to a Hausdorff group, the
image of an open subgroup is open: it is compact, hence closed, and of finite index. -/
theorem isOpen_map_of_surjective (φ : G →* H) (hφ : Continuous φ)
    (hsurj : Function.Surjective φ) {U : Subgroup G} (hU : IsOpen (U : Set G)) :
    IsOpen ((U.map φ : Subgroup H) : Set H) := by
  have hUc : IsClosed (U : Set G) := Subgroup.isClosed_of_isOpen U hU
  have : Finite (G ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : (U.map φ).FiniteIndex :=
    ⟨fun h0 => Subgroup.FiniteIndex.index_ne_zero (H := U)
      (Nat.eq_zero_of_zero_dvd (h0 ▸ Subgroup.index_map_dvd U hsurj))⟩
  have hmc : IsClosed ((U.map φ : Subgroup H) : Set H) := by
    rw [Subgroup.coe_map]
    exact (hUc.isCompact.image hφ).isClosed
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ hmc

end Image

section Maps

variable {p : ℕ} [Fact p.Prime] {G₁ G₂ : Type u} [Group G₁] [TopologicalSpace G₁]
  [IsTopologicalGroup G₁] [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]

omit [IsTopologicalGroup G₁] [IsTopologicalGroup G₂] in
/-- Precomposition with a surjective homomorphism is injective on characters. -/
theorem injective_comp_of_surjective (φ : G₁ →ₜ* G₂) (hφ : Function.Surjective φ) :
    Function.Injective fun χ : G₂ →ₜ* Multiplicative (ZMod p) => χ.comp φ := by
  intro χ χ' h
  ext y
  obtain ⟨g, rfl⟩ := hφ y
  exact DFunLike.congr_fun h g

omit [IsTopologicalGroup G₁] in
/-- If `G₂` is pro-`p` and precomposition with `φ` is injective on characters, then `φ` is
surjective: otherwise its closed image lies in the kernel of a nontrivial character. -/
theorem surjective_of_injective_comp [CompactSpace G₁] (hG₂ : IsProPGroup p G₂)
    (φ : G₁ →ₜ* G₂)
    (hinj : Function.Injective fun χ : G₂ →ₜ* Multiplicative (ZMod p) => χ.comp φ) :
    Function.Surjective φ := by
  obtain ⟨hc, ht2, htd, hG⟩ := hG₂
  let S : Subgroup G₂ := φ.toMonoidHom.range
  have hS : IsClosed (S : Set G₂) := by
    rw [MonoidHom.coe_range]
    exact (isCompact_range φ.continuous).isClosed
  by_contra hns
  have hne : S ≠ ⊤ := fun h => hns (MonoidHom.range_eq_top.mp h)
  obtain ⟨χ, hχ1, hχo, hSχ⟩ := Langlands.ProP.exists_ne_one_le_ker hG hS hne
  let χc : G₂ →ₜ* Multiplicative (ZMod p) :=
    ⟨χ, Langlands.ProP.continuous_of_isOpen_ker χ hχo⟩
  have h1 : χc.comp φ = (1 : G₂ →ₜ* Multiplicative (ZMod p)).comp φ := by
    ext g
    exact hSχ ⟨g, rfl⟩
  have h2 := hinj h1
  apply hχ1
  ext y
  exact DFunLike.congr_fun h2 y

omit [IsTopologicalGroup G₁] [IsTopologicalGroup G₂] in
/-- Precomposition with a continuous bijection from a compact group to a Hausdorff group is
bijective on characters: the inverse is continuous. -/
theorem bijective_comp_of_bijective [CompactSpace G₁] [T2Space G₂] (φ : G₁ →ₜ* G₂)
    (hφ : Function.Bijective φ) :
    Function.Bijective fun χ : G₂ →ₜ* Multiplicative (ZMod p) => χ.comp φ := by
  refine ⟨injective_comp_of_surjective φ hφ.2, fun χ₁ => ?_⟩
  let e : G₁ ≃* G₂ := MulEquiv.ofBijective φ.toMonoidHom hφ
  let h : G₁ ≃ₜ G₂ := φ.continuous.homeoOfEquivCompactToT2 (f := e.toEquiv)
  let ψ : G₂ →ₜ* G₁ := ⟨e.symm.toMonoidHom, h.symm.continuous⟩
  refine ⟨χ₁.comp ψ, ?_⟩
  ext g
  change χ₁ (e.symm (e g)) = χ₁ g
  rw [MulEquiv.symm_apply_apply]

/-- **The kernel of `φ` lies in every open normal subgroup** when `φ : G₁ → G₂` is a surjective
continuous homomorphism of free pro-`p` groups and precomposition with `φ` is surjective on
characters. For an open normal `U ⊆ G₁`, the free generators `y j` of `G₂` lift to `z j ∈ G₁`,
inside `U` when `y j ∈ φ(U)`; the homomorphism `σ : G₂ → G₁ ⧸ U` with `σ (y j) = z j` satisfies
`σ ∘ φ = (G₁ → G₁ ⧸ U)`, because a character of `G₁` killing their equalizer comes from a
character of `G₂` killing all `y j`. -/
theorem ker_le_of_surjective_comp (hG₁ : IsFreeProPGroup p G₁) (hG₂ : IsFreeProPGroup p G₂)
    (φ : G₁ →ₜ* G₂) (hsurj : Function.Surjective φ)
    (hcomp : Function.Surjective fun χ : G₂ →ₜ* Multiplicative (ZMod p) => χ.comp φ)
    (U : OpenNormalSubgroup G₁) : φ.toMonoidHom.ker ≤ U.toSubgroup := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨⟨hc₁, ht₁, htd₁, hG₁p⟩, -⟩ := hG₁
  obtain ⟨⟨hc₂, ht₂, htd₂, hG₂p⟩, I, y, hyU, hyfree⟩ := hG₂
  let V : Subgroup G₂ := U.toSubgroup.map φ.toMonoidHom
  have hVo : IsOpen (V : Set G₂) :=
    isOpen_map_of_surjective φ.toMonoidHom φ.continuous hsurj U.isOpen
  let V' : OpenNormalSubgroup G₂ :=
    { toSubgroup := V, isOpen' := hVo, isNormal' := U.isNormal'.map _ hsurj }
  -- lifts of the generators
  have hlift : ∀ j, ∃ z : G₁, φ z = y j ∧ (y j ∈ V → z ∈ U.toSubgroup) := by
    intro j
    by_cases hj : y j ∈ V
    · obtain ⟨u, hu, hue⟩ := Subgroup.mem_map.mp hj
      exact ⟨u, hue, fun _ => hu⟩
    · obtain ⟨z, hz⟩ := hsurj (y j)
      exact ⟨z, hz, fun h => absurd h hj⟩
  choose z hzφ hzU using hlift
  let π : G₁ →* G₁ ⧸ U.toSubgroup := QuotientGroup.mk' U.toSubgroup
  obtain ⟨σ, ⟨hσo, hσy⟩, -⟩ := hyfree (G₁ ⧸ U.toSubgroup) (hG₁p U) (fun j => π (z j))
    ((hyU V').subset fun j hj hjV => hj ((QuotientGroup.eq_one_iff _).mpr (hzU j hjV)))
  -- `σ ∘ φ` is the projection
  have hS : σ.comp φ.toMonoidHom = π := by
    let S : Subgroup G₁ := MonoidHom.eqLocus (σ.comp φ.toMonoidHom) π
    suffices hS : S = ⊤ by
      ext g
      have : g ∈ S := hS ▸ Subgroup.mem_top g
      exact this
    have hSo : IsOpen (S : Set G₁) := by
      refine Subgroup.isOpen_mono (H₁ := (σ.comp φ.toMonoidHom).ker ⊓ U.toSubgroup)
        (fun g hg => ?_) ((hσo.preimage φ.continuous).inter U.isOpen)
      have hg₁ : σ (φ g) = 1 := hg.1
      have hg₂ : π g = 1 := (QuotientGroup.eq_one_iff g).mpr hg.2
      change σ (φ g) = π g
      rw [hg₁, hg₂]
    by_contra hne
    obtain ⟨χ₁, hχ1, hχo, hSχ⟩ :=
      Langlands.ProP.exists_ne_one_le_ker hG₁p (Subgroup.isClosed_of_isOpen _ hSo) hne
    obtain ⟨χ₂, hχ₂⟩ := hcomp ⟨χ₁, Langlands.ProP.continuous_of_isOpen_ker χ₁ hχo⟩
    have hzS : ∀ j, z j ∈ S := fun j => by
      change σ (φ (z j)) = π (z j)
      rw [hzφ, hσy]
    have hχ₂y : ∀ j, χ₂ (y j) = 1 := fun j => by
      rw [← hzφ j]
      exact (DFunLike.congr_fun hχ₂ (z j)).trans (hSχ (hzS j))
    -- by uniqueness for `G₂`, the character `χ₂` is trivial
    let χ₂' : G₂ →* ULift.{u} (Multiplicative (ZMod p)) :=
      MulEquiv.ulift.symm.toMonoidHom.comp χ₂.toMonoidHom
    have hL : IsPGroup p (ULift.{u} (Multiplicative (ZMod p))) :=
      IsPGroup.of_card (n := 1) (by
        rw [pow_one, Nat.card_ulift, Langlands.ProP.nat_card_multiplicative_zmod])
    have hker : IsOpen (χ₂'.ker : Set G₂) := by
      have : χ₂'.ker = χ₂.toMonoidHom.ker := by
        ext g
        simp [χ₂', MonoidHom.mem_ker]
      rw [this]
      exact Langlands.ProP.isOpen_ker_of_continuous _ χ₂.continuous
    obtain ⟨ω, -, huniq⟩ := hyfree (ULift.{u} (Multiplicative (ZMod p))) hL (fun _ => 1)
      (by simp)
    have h1 : χ₂' = 1 :=
      (huniq χ₂' ⟨hker, fun j => by simp [χ₂', hχ₂y j]⟩).trans
        (huniq 1 ⟨by rw [MonoidHom.ker_one]; exact isOpen_univ, fun j => rfl⟩).symm
    apply hχ1
    ext g
    have h2 : χ₂ (φ g) = 1 := by
      have := congrArg ULift.down (DFunLike.congr_fun h1 (φ g))
      exact this
    exact (DFunLike.congr_fun hχ₂ g).symm.trans h2
  intro g hg
  have hφg : φ g = 1 := hg
  have : π g = 1 := by
    rw [← hS]
    change σ (φ g) = 1
    rw [hφg, map_one]
  exact (QuotientGroup.eq_one_iff g).mp this

/-- A continuous homomorphism of free pro-`p` groups that is bijective on characters is
injective. -/
theorem injective_of_bijective_comp (hG₁ : IsFreeProPGroup p G₁) (hG₂ : IsFreeProPGroup p G₂)
    (φ : G₁ →ₜ* G₂)
    (hcomp : Function.Bijective fun χ : G₂ →ₜ* Multiplicative (ZMod p) => χ.comp φ) :
    Function.Injective φ := by
  have : CompactSpace G₁ := hG₁.1.1
  have : T2Space G₁ := hG₁.1.2.1
  have : TotallyDisconnectedSpace G₁ := hG₁.1.2.2.1
  have hsurj := surjective_of_injective_comp hG₂.1 φ hcomp.1
  rw [injective_iff_map_eq_one]
  intro g hg
  by_contra hne
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := g)) (Ne.symm hne)
  exact hU (ker_le_of_surjective_comp hG₁ hG₂ φ hsurj hcomp.2 U hg) rfl

/-- **Free pro-`p` groups and characters** (Katz 1986, (2.3.7), p. 96). A continuous
homomorphism `φ : G₁ → G₂` of free pro-`p` groups is bijective if and only if precomposition
with `φ` is bijective on continuous `𝔽_p`-characters, and surjective if and only if this
precomposition is injective. -/
theorem freeProP_bijective_iff_and_surjective_iff (φ : G₁ →ₜ* G₂)
    (hG₁ : IsFreeProPGroup p G₁) (hG₂ : IsFreeProPGroup p G₂) :
    (Function.Bijective φ ↔
        Function.Bijective fun χ : G₂ →ₜ* Multiplicative (ZMod p) => χ.comp φ) ∧
      (Function.Surjective φ ↔
        Function.Injective fun χ : G₂ →ₜ* Multiplicative (ZMod p) => χ.comp φ) := by
  have : CompactSpace G₁ := hG₁.1.1
  have : T2Space G₂ := hG₂.1.2.1
  exact ⟨⟨bijective_comp_of_bijective φ, fun h =>
      ⟨injective_of_bijective_comp hG₁ hG₂ φ h, surjective_of_injective_comp hG₂.1 φ h.1⟩⟩,
    ⟨injective_comp_of_surjective φ, surjective_of_injective_comp hG₂.1 φ⟩⟩

end Maps

end Langlands.Henniart.Laumon
