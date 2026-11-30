import Langlands.Group.TitsBorelThickness
import Langlands.Group.TitsSystemBruhat
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.GroupTheory.Index
import Mathlib.SetTheory.Cardinal.NatCard
import Langlands.Group.TitsRestrictedPolysimplicial

/-! # Indices of Borel subgroups in a Tits system

For a Tits system `(B, N, S)` in a group `G`:

* `IsTitsSystem.borelsBelowEquivQuotient`: for a subgroup `Q ⊇ B`, the conjugates of `B`
  contained in `Q` correspond to the left cosets of `B` in `Q`, so their number is the index
  `[Q : B]` (`IsTitsSystem.ncard_borelsBelow`).
* `IsTitsSystem.relIndex_standardParabolic_singleton`: for a simple reflection `s`
  represented by `n ∈ N`, if the index `[B : B ∩ nBn⁻¹]` is finite, then the parabolic
  subgroup `B ∪ BnB` satisfies `[B ∪ BnB : B] = [B : B ∩ nBn⁻¹] + 1`.
-/

noncomputable section

namespace Langlands.Group

open TitsSystem RelativeWeyl

universe u v

variable {G : Type u} {W : Type v} [Group G] [Group W]
  {B N : Subgroup G} {π : N →* W} {S : Set W}

namespace IsTitsSystem

variable (h : IsTitsSystem B N π S)
include h

/-- For `B ≤ Q`, the conjugates of `B` contained in `Q` correspond to the cosets `Q/B`:
`q B ↦ q B q⁻¹`. -/
def borelsBelowEquivQuotient {Q : Subgroup G} (hBQ : B ≤ Q) :
    ↥(borelsBelow B Q) ≃ Q ⧸ B.subgroupOf Q := by
  refine (Equiv.ofBijective (fun q : Q ⧸ B.subgroupOf Q =>
    (Quotient.liftOn' q (fun q : Q => (⟨conjugateSubgroup (q : G) B,
        ⟨⟨q, rfl⟩, (h.conjugate_borel_le_iff hBQ q).2 q.2⟩⟩ : ↥(borelsBelow B Q)))
      (fun q q' hqq' => ?_))) ⟨?_, ?_⟩).symm
  · apply Subtype.ext
    have hm : (q : G)⁻¹ * q' ∈ B := by
      have := (QuotientGroup.leftRel_apply).1 hqq'
      exact Subgroup.mem_subgroupOf.1 this
    exact ((h.conjugate_borel_eq_iff q' q).2 hm).symm
  · intro a b hab
    induction a using QuotientGroup.induction_on with
    | H q =>
    induction b using QuotientGroup.induction_on with
    | H q' =>
    have hab' : conjugateSubgroup (q : G) B = conjugateSubgroup (q' : G) B :=
      congrArg Subtype.val hab
    apply QuotientGroup.eq.2
    rw [Subgroup.mem_subgroupOf]
    simpa using (h.conjugate_borel_eq_iff q' q).1 hab'.symm
  · rintro ⟨H, ⟨g, rfl⟩, hle⟩
    refine ⟨QuotientGroup.mk ⟨g, (h.conjugate_borel_le_iff hBQ g).1 hle⟩, ?_⟩
    rfl

/-- For `B ≤ Q`, the number of conjugates of `B` contained in `Q` is the index `[Q : B]`. -/
theorem ncard_borelsBelow {Q : Subgroup G} (hBQ : B ≤ Q) :
    (borelsBelow B Q).ncard = B.relIndex Q := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (h.borelsBelowEquivQuotient hBQ),
    Subgroup.relIndex, Subgroup.index]

/-- The standard parabolic subset of a simple reflection is `B ∪ BnB`. -/
theorem mem_standardParabolic_singleton_iff {s : W} (hs : s ∈ S) (g : G) :
    g ∈ standardParabolic B π {s} ↔ g ∈ B ∨ g ∈ cell B π s := by
  have hcl : (Subgroup.closure ({s} : Set W) : Set W) = {1, s} := by
    ext w
    rw [SetLike.mem_coe, Subgroup.mem_closure_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, rfl⟩
      rcases Int.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · left
        rw [← two_mul, zpow_mul, zpow_two, h.mul_self s hs, one_zpow]
      · right
        rw [zpow_add, zpow_one, zpow_mul, zpow_two, h.mul_self s hs, one_zpow, one_mul]
    · rintro (rfl | rfl)
      · exact ⟨0, zpow_zero _⟩
      · exact ⟨1, zpow_one _⟩
  rw [mem_standardParabolic]
  constructor
  · rintro ⟨w, hw, hg⟩
    rw [← SetLike.mem_coe, hcl] at hw
    rcases hw with rfl | rfl
    · exact Or.inl (h.mem_cell_one_iff.1 hg)
    · exact Or.inr hg
  · rintro (hg | hg)
    · exact ⟨1, Subgroup.one_mem _, h.mem_cell_one_iff.2 hg⟩
    · exact ⟨s, Subgroup.subset_closure rfl, hg⟩

/-- **Index of `B` in a rank-one parabolic subgroup.** For a simple reflection `s` represented
by `n ∈ N`, with `[B : B ∩ nBn⁻¹]` finite,
`[B ∪ BnB : B] = [B : B ∩ nBn⁻¹] + 1`: the cosets of `B` in `BnB` are the `b n B`, and
`b n B = b' n B` exactly when `b'⁻¹ b ∈ nBn⁻¹`. -/
theorem relIndex_standardParabolic_singleton {s : W} (hs : s ∈ S) (n : N) (hn : π n = s)
    [Finite (B ⧸ (conjugateSubgroup (n : G) B).subgroupOf B)] :
    B.relIndex (h.standardParabolicSubgroup (Set.singleton_subset_iff.2 hs)) =
      (conjugateSubgroup (n : G) B).relIndex B + 1 := by
  set Q := h.standardParabolicSubgroup (Set.singleton_subset_iff.2 hs)
  have hmemQ : ∀ g : G, g ∈ Q ↔ g ∈ B ∨ g ∈ cell B π s := fun g =>
    h.mem_standardParabolic_singleton_iff hs g
  have hnQ : (n : G) ∈ Q := (hmemQ n).2 (Or.inr (hn ▸ coe_mem_cell n))
  have hBQ : B ≤ Q := fun b hb => (hmemQ b).2 (Or.inl hb)
  have hnB : (n : G) ∉ B := by
    rw [h.mem_iff n, hn]
    exact h.ne_one s hs
  -- The map `Option (B / (B ∩ nBn⁻¹)) → Q / B`.
  let f : Option (B ⧸ (conjugateSubgroup (n : G) B).subgroupOf B) → Q ⧸ B.subgroupOf Q :=
    fun o => o.elim (QuotientGroup.mk 1) fun c =>
      Quotient.liftOn' c (fun b : B => (QuotientGroup.mk ⟨(b : G) * n,
        Q.mul_mem (hBQ b.2) hnQ⟩ : Q ⧸ B.subgroupOf Q)) (fun b b' hbb' => by
          apply QuotientGroup.eq.2
          rw [Subgroup.mem_subgroupOf]
          have hm := Subgroup.mem_subgroupOf.1 ((QuotientGroup.leftRel_apply).1 hbb')
          rw [mem_conjugateSubgroup_iff_inv] at hm
          simpa [mul_assoc] using hm)
  have hf : Function.Bijective f := by
    constructor
    · rintro (_ | c) (_ | c') hcc'
      · rfl
      · exfalso
        induction c' using QuotientGroup.induction_on with
        | H b =>
        have := QuotientGroup.eq.1 hcc'
        rw [Subgroup.mem_subgroupOf] at this
        apply hnB
        have hb : (b : G) * n ∈ B := by simpa using this
        simpa [mul_assoc] using B.mul_mem (B.inv_mem b.2) hb
      · exfalso
        induction c using QuotientGroup.induction_on with
        | H b =>
        have := QuotientGroup.eq.1 hcc'
        rw [Subgroup.mem_subgroupOf] at this
        apply hnB
        have hb : ((b : G) * n)⁻¹ ∈ B := by simpa using this
        have := B.mul_mem (B.inv_mem b.2) (B.inv_mem hb)
        simpa [mul_assoc] using this
      · induction c using QuotientGroup.induction_on with
        | H b =>
        induction c' using QuotientGroup.induction_on with
        | H b' =>
        congr 1
        apply QuotientGroup.eq.2
        rw [Subgroup.mem_subgroupOf, mem_conjugateSubgroup_iff_inv]
        have := QuotientGroup.eq.1 hcc'
        rw [Subgroup.mem_subgroupOf] at this
        simpa [mul_assoc] using this
    · intro q
      induction q using QuotientGroup.induction_on with
      | H q =>
      rcases (hmemQ q).1 q.2 with hq | hq
      · refine ⟨none, ?_⟩
        apply QuotientGroup.eq.2
        rw [Subgroup.mem_subgroupOf]
        simpa using hq
      · obtain ⟨b, hb, b', hb', hqe⟩ := (mem_cell_iff h.ker_eq.le n).1 (hn ▸ hq)
        refine ⟨some (QuotientGroup.mk ⟨b, hb⟩), ?_⟩
        apply QuotientGroup.eq.2
        rw [Subgroup.mem_subgroupOf]
        change ((b : G) * n)⁻¹ * q ∈ B
        rw [hqe]
        simpa [mul_assoc] using hb'
  have hcard := Nat.card_congr (Equiv.ofBijective f hf)
  rw [Finite.card_option] at hcard
  rw [Subgroup.relIndex, Subgroup.index, ← hcard, Subgroup.relIndex, Subgroup.index]

end IsTitsSystem

end Langlands.Group
