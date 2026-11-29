import Langlands.Correspondence.Laumon.ProPCoverComparison
import Langlands.GroupTheory.ProPCharacters

/-!
# The maximal pro-`p` quotient is a pro-`p` group

For a compact topological group `G`, the maximal pro-`p` quotient
`maximalProPQuotient p G = G ⧸ maximalProPKernel p G` is a pro-`p` group, and every continuous
homomorphism from `G` to a discrete `p`-group factors uniquely through it (Katz 1986, (2.3.8),
pp. 96–97).
-/

namespace Langlands.Henniart.Laumon

open Topology

section Group

variable {p : ℕ} {G : Type*} [Group G]

/-- A quotient `G ⧸ U` is a `p`-group if and only if a `p`-power power of every element of `G`
lies in `U`. -/
theorem isPGroup_quotient_iff {U : Subgroup G} [U.Normal] :
    IsPGroup p (G ⧸ U) ↔ ∀ g : G, ∃ k : ℕ, g ^ p ^ k ∈ U := by
  constructor
  · intro h g
    obtain ⟨k, hk⟩ := h (g : G ⧸ U)
    exact ⟨k, by rwa [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hk⟩
  · intro h q
    induction q using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨k, hk⟩ := h g
      exact ⟨k, by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hk⟩

/-- If `G ⧸ U` and `G ⧸ V` are `p`-groups, so is `G ⧸ (U ⊓ V)`. -/
theorem isPGroup_quotient_inf {U V : Subgroup G} [U.Normal] [V.Normal]
    (hU : IsPGroup p (G ⧸ U)) (hV : IsPGroup p (G ⧸ V)) : IsPGroup p (G ⧸ (U ⊓ V)) := by
  rw [isPGroup_quotient_iff] at hU hV ⊢
  intro g
  obtain ⟨a, ha⟩ := hU g
  obtain ⟨b, hb⟩ := hV g
  refine ⟨a + b, ?_, ?_⟩
  · rw [pow_add, pow_mul]
    exact U.pow_mem ha _
  · rw [pow_add, mul_comm, pow_mul]
    exact V.pow_mem hb _

end Group

section Topological

variable {p : ℕ} {G : Type*} [Group G] [TopologicalSpace G]

theorem mem_maximalProPKernel_iff {g : G} :
    g ∈ maximalProPKernel p G ↔
      ∀ U : OpenNormalSubgroup G, IsPGroup p (G ⧸ U.toSubgroup) → g ∈ U.toSubgroup :=
  Iff.rfl

/-- The maximal pro-`p` kernel lies in every open normal subgroup with `p`-group quotient. -/
theorem maximalProPKernel_le {U : OpenNormalSubgroup G} (hU : IsPGroup p (G ⧸ U.toSubgroup)) :
    maximalProPKernel p G ≤ U.toSubgroup :=
  fun _ hg => hg U hU

variable [IsTopologicalGroup G]

/-- The open normal subgroup `⊤`. -/
private def topOpenNormal : OpenNormalSubgroup G :=
  { toOpenSubgroup := ⊤, isNormal' := (⊤ : Subgroup G).normal_of_characteristic }

omit [IsTopologicalGroup G] in
/-- The kernel of a homomorphism to a `p`-group with open kernel contains the maximal pro-`p`
kernel. -/
theorem maximalProPKernel_le_ker {Q : Type*} [Group Q] (hQ : IsPGroup p Q) (ψ : G →* Q)
    (hψ : IsOpen (ψ.ker : Set G)) : maximalProPKernel p G ≤ ψ.ker := by
  let U : OpenNormalSubgroup G :=
    { toSubgroup := ψ.ker, isOpen' := hψ, isNormal' := inferInstance }
  refine maximalProPKernel_le (U := U) ?_
  change IsPGroup p (G ⧸ ψ.ker)
  rw [isPGroup_quotient_iff]
  intro g
  obtain ⟨k, hk⟩ := hQ (ψ g)
  exact ⟨k, by rw [MonoidHom.mem_ker, map_pow]; exact hk⟩

/-- The maximal pro-`p` kernel is closed. -/
theorem isClosed_maximalProPKernel : IsClosed (maximalProPKernel p G : Set G) := by
  have : (maximalProPKernel p G : Set G) =
      ⋂ U : {U : OpenNormalSubgroup G // IsPGroup p (G ⧸ U.toSubgroup)},
        (U.1.toSubgroup : Set G) := by
    ext g
    simp only [Set.mem_iInter, SetLike.mem_coe, Subtype.forall]
    exact Iff.rfl
  rw [this]
  exact isClosed_iInter fun U => Subgroup.isClosed_of_isOpen _ U.1.isOpen

variable [CompactSpace G]

/-- In a compact group, every open normal subgroup containing the maximal pro-`p` kernel has a
`p`-group as quotient. -/
theorem isPGroup_quotient_of_maximalProPKernel_le {U : Subgroup G} [U.Normal]
    (hU : IsOpen (U : Set G)) (hK : maximalProPKernel p G ≤ U) : IsPGroup p (G ⧸ U) := by
  let ι := {V : OpenNormalSubgroup G // IsPGroup p (G ⧸ V.toSubgroup)}
  have : Nonempty ι := ⟨⟨topOpenNormal, by
    change IsPGroup p (G ⧸ (⊤ : Subgroup G))
    rw [isPGroup_quotient_iff]
    exact fun g => ⟨0, Subgroup.mem_top _⟩⟩⟩
  obtain ⟨V, hV⟩ := hU.isClosed_compl.isCompact.elim_directed_cover
    (fun V : ι => (V.1.toSubgroup : Set G)ᶜ)
    (fun V => (Subgroup.isClosed_of_isOpen _ V.1.isOpen).isOpen_compl)
    (by
      intro g hg
      have : g ∉ maximalProPKernel p G := fun h => hg (hK h)
      rw [mem_maximalProPKernel_iff] at this
      push Not at this
      obtain ⟨V, hV, hgV⟩ := this
      exact Set.mem_iUnion.mpr ⟨⟨V, hV⟩, hgV⟩)
    (by
      intro V₁ V₂
      refine ⟨⟨V₁.1 ⊓ V₂.1, isPGroup_quotient_inf V₁.2 V₂.2⟩, ?_, ?_⟩
      · exact Set.compl_subset_compl.mpr fun g hg => hg.1
      · exact Set.compl_subset_compl.mpr fun g hg => hg.2)
  have hVU : V.1.toSubgroup ≤ U := fun g hg => by
    by_contra h
    exact hV h hg
  have h2 := V.2
  rw [isPGroup_quotient_iff] at h2 ⊢
  intro g
  obtain ⟨k, hk⟩ := h2 g
  exact ⟨k, hVU hk⟩

/-- For `U` open normal with `p`-group quotient, the projection
`maximalProPQuotient p G → G ⧸ U`. -/
private def toQuotient (U : OpenNormalSubgroup G) (hU : IsPGroup p (G ⧸ U.toSubgroup)) :
    maximalProPQuotient p G →* G ⧸ U.toSubgroup :=
  QuotientGroup.map _ _ (MonoidHom.id G) (maximalProPKernel_le hU)

omit [IsTopologicalGroup G] [CompactSpace G] in
private theorem continuous_toQuotient (U : OpenNormalSubgroup G)
    (hU : IsPGroup p (G ⧸ U.toSubgroup)) : Continuous (toQuotient U hU) :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr QuotientGroup.continuous_mk

/-- The maximal pro-`p` quotient is totally separated (hence Hausdorff and totally
disconnected). -/
instance totallySeparatedSpace_maximalProPQuotient :
    TotallySeparatedSpace (maximalProPQuotient p G) := by
  rw [totallySeparatedSpace_iff_exists_isClopen]
  intro x y hxy
  induction x using QuotientGroup.induction_on with
  | H a =>
  induction y using QuotientGroup.induction_on with
  | H b =>
  have hab : a⁻¹ * b ∉ maximalProPKernel p G := by
    intro h
    exact hxy (QuotientGroup.eq.mpr h)
  rw [mem_maximalProPKernel_iff] at hab
  push Not at hab
  obtain ⟨U, hU, habU⟩ := hab
  have : DiscreteTopology (G ⧸ U.toSubgroup) := QuotientGroup.discreteTopology U.isOpen
  refine ⟨toQuotient U hU ⁻¹' {(a : G ⧸ U.toSubgroup)}, ?_, rfl, ?_⟩
  · exact (isClopen_discrete _).preimage (continuous_toQuotient U hU)
  · intro h
    exact habU (QuotientGroup.eq.mp (Set.mem_singleton_iff.mp h).symm)

/-- **The maximal pro-`p` quotient of a compact group is a pro-`p` group.** -/
theorem isProPGroup_maximalProPQuotient [Fact p.Prime] :
    IsProPGroup p (maximalProPQuotient p G) := by
  refine ⟨inferInstance, inferInstance, inferInstance, fun W => ?_⟩
  let U : Subgroup G := W.toSubgroup.comap (QuotientGroup.mk' (maximalProPKernel p G))
  have hUo : IsOpen (U : Set G) := W.isOpen.preimage QuotientGroup.continuous_mk
  have hKU : maximalProPKernel p G ≤ U := fun g hg => by
    change ((g : maximalProPQuotient p G)) ∈ W.toSubgroup
    rw [(QuotientGroup.eq_one_iff g).mpr hg]
    exact W.toSubgroup.one_mem
  have hU := isPGroup_quotient_of_maximalProPKernel_le hUo hKU
  rw [isPGroup_quotient_iff] at hU ⊢
  intro q
  induction q using QuotientGroup.induction_on with
  | H g =>
    obtain ⟨k, hk⟩ := hU g
    exact ⟨k, hk⟩

end Topological

section Characters

variable {p : ℕ} {G : Type*} [Group G] [TopologicalSpace G]

/-- **Characters descend to the maximal pro-`p` quotient.** A continuous homomorphism from a
topological group `G` to a discrete `p`-group factors uniquely through `maximalProPQuotient p G`
by a continuous homomorphism. -/
theorem existsUnique_continuousMonoidHom_maximalProPQuotient {Q : Type*} [Group Q]
    [TopologicalSpace Q] [DiscreteTopology Q] (hQ : IsPGroup p Q) (ψ : G →ₜ* Q) :
    ∃! χ : maximalProPQuotient p G →ₜ* Q, ∀ g : G, χ (QuotientGroup.mk g) = ψ g := by
  have hle : maximalProPKernel p G ≤ ψ.toMonoidHom.ker :=
    maximalProPKernel_le_ker hQ ψ.toMonoidHom
      (Langlands.ProP.isOpen_ker_of_continuous ψ.toMonoidHom ψ.continuous)
  let χ₀ : maximalProPQuotient p G →* Q := QuotientGroup.lift _ ψ.toMonoidHom hle
  have hχ₀ : Continuous χ₀ :=
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr ψ.continuous
  refine ⟨⟨χ₀, hχ₀⟩, fun g => rfl, fun χ hχ => ?_⟩
  ext q
  induction q using QuotientGroup.induction_on with
  | H g => exact hχ g

end Characters

end Langlands.Henniart.Laumon
