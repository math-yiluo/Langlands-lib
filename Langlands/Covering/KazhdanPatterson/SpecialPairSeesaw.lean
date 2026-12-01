import Langlands.Covering.KazhdanPatterson.SpecialPairCompatibility

/-! # Special pairs with `H₁ ≤ H₂` and `N₂ ≤ N₁`

Kaplan–Lapid–Zou, Lemma 3.16 (1)–(4). Let `(H₁, N₁)` and `(H₂, N₂)` be special pairs with kernel
`A` in a group `G`, with `H₁ ≤ H₂` and `N₂ ≤ N₁`. Write `N₁' = N₁ ∩ H₂`, `N₁'' = N₁ ∩ Z(H₂)`,
`N'₁,₂ = N₁' N₂` and `N''₁,₂ = N₁'' N₂`; here `Z(K)` is the centre of a subgroup `K`, as a
subgroup of `G` (`(center K).map K.subtype`), `Z_G(Y)` is the centralizer of `Y` in `G`, and
`Z_X(Y) = X ∩ Z_G(Y)`, so that `Z_X(G) = X ∩ Z(G)`.

* Part (1): `N₁'` and `N₂` commute, and `N₁' ∩ N₂ = N₂ ∩ H₂ = Z(N₁') ∩ Z(N₂)`.
* Part (2): `(H₁, N₁')` is a special pair in `H₂`, `H₁ ∩ N₁' = H₁ ∩ N₁` and
  `Z(N₁') = N₁'' (N₁ ∩ H₁)`.
* Part (3): `(H₂, N''₁,₂)` is a special pair in `G`, with (3.17a)
  `H₂ ∩ N''₁,₂ = N₁'' = Z(H₂) ∩ N₁' = Z_{N₁''}(G) (N₂ ∩ H₂) = Z_{N₁'}(G) (N₂ ∩ H₂)` and the first
  equality `Z_{N''₁,₂}(G) = Z_{N₁}(G)` of (3.17b). The second equality
  `Z_{N₁}(G) = Z_{N₂}(G) Z_{N₁'}(G)` of (3.17b) is the Library's
  `IsSpecialPair.inf_center_eq_sup_of_le` for `(H₂, N₂)`, under its hypotheses
  `IsSpecialPair A H₂ N₂`, `N₂ ≤ N₁`, `A ≤ Z(G)`, `[IsCyclic A]` and `[Finite A]`.
* Part (4): `N'₁,₂` is coisotropic in `N₁`, `Z_{N₁}(N'₁,₂) = Z(N'₁,₂)`, and (3.17c)
  `Z(N'₁,₂) = Z(N₁') Z(N₂) = Z(N₁) (N₂ ∩ H₂)`.

The statements proved by the index arguments of Lemma 3.9 (the last equality of part (2), the
third and fourth equalities of (3.17a), both equalities of (3.17b) and the second equality of
(3.17c)) assume that `A` is a finite cyclic subgroup of `Z(G)`, as it is for the source's
`A`-coverings; the special-pair statement of part (3) assumes that `A` is normal.

The source prints `N₁'' = Z_{N₁}(H₂) = N₁ ∩ Z(H₂)`. With its convention `Z_X(Y) = X ∩ Z_G(Y)`,
the middle term `N₁ ∩ Z_G(H₂)` contains `N₂` and can be larger than `N₁ ∩ Z(H₂)`; the source's
proof uses `N₁'' ≤ H₂`, so the module takes `N₁'' = N₁ ∩ Z(H₂)`, which equals
`Z_{N₁'}(H₂) = N₁' ∩ Z_G(H₂)` (`seesawCenterPart_eq_inf_centralizer`). -/

namespace Langlands.KazhdanPatterson

open Subgroup

universe uG

section Helpers

variable {G : Type uG} [Group G]

/-- An element centralizing two subgroups centralizes the subgroup they generate. -/
theorem mem_centralizer_sup {K M : Subgroup G} {x : G} (hK : x ∈ centralizer (K : Set G))
    (hM : x ∈ centralizer (M : Set G)) : x ∈ centralizer ((K ⊔ M : Subgroup G) : Set G) := by
  have hle : K ⊔ M ≤ centralizer ({x} : Set G) := sup_le
    (fun k hk => Subgroup.mem_centralizer_singleton_iff.mpr (hK k hk))
    (fun m hm => Subgroup.mem_centralizer_singleton_iff.mpr (hM m hm))
  exact fun y hy => Subgroup.mem_centralizer_singleton_iff.mp (hle hy)

/-- If `K ≤ M` and `[M : Z_M(G)] = [K : Z_K(G)]` is finite, then `M = Z_M(G) K`. -/
theorem eq_inf_center_sup_of_relIndex_eq {K M : Subgroup G} (hKM : K ≤ M)
    (hidx : (center G).relIndex M = (center G).relIndex K) (hne : (center G).relIndex K ≠ 0) :
    M = (M ⊓ center G) ⊔ K := by
  have hmul := Subgroup.relIndex_mul_relIndex (center G) (K ⊔ center G) (M ⊔ center G)
    le_sup_right (sup_le_sup_right hKM _)
  rw [Subgroup.relIndex_sup_right, Subgroup.relIndex_sup_right, hidx] at hmul
  have hS : M ≤ K ⊔ center G :=
    le_sup_left.trans (Subgroup.relIndex_eq_one.mp ((mul_eq_left₀ hne).mp hmul))
  refine le_antisymm (fun x hx => ?_) (sup_le inf_le_left hKM)
  obtain ⟨k, hk, c, hc, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp (hS hx)
  have hcM : c ∈ M := by
    have := M.mul_mem (M.inv_mem (hKM hk)) hx
    rwa [inv_mul_cancel_left] at this
  rw [sup_comm]
  exact Subgroup.mul_mem_sup hk ⟨hcM, hc⟩

end Helpers

section Subgroups

variable {G : Type uG} [Group G]

/-- Kaplan–Lapid–Zou, Lemma 3.16: `N₁'' = N₁ ∩ Z(H₂)`, the elements of `N₁` that lie in the
centre of `H₂`. -/
abbrev seesawCenterPart (N₁ H₂ : Subgroup G) : Subgroup G :=
  N₁ ⊓ (center H₂).map H₂.subtype

/-- Kaplan–Lapid–Zou, Lemma 3.16: `N''₁,₂ = N₁'' N₂`, where `N₁'' = N₁ ∩ Z(H₂)`. -/
abbrev seesawSubgroup (N₁ H₂ N₂ : Subgroup G) : Subgroup G :=
  seesawCenterPart N₁ H₂ ⊔ N₂

/-- `N₁'' = N₁ ∩ Z(H₂)` is the centralizer `Z_{N₁'}(H₂) = N₁' ∩ Z_G(H₂)` of `H₂` in
`N₁' = N₁ ∩ H₂`. -/
theorem seesawCenterPart_eq_inf_centralizer (N₁ H₂ : Subgroup G) :
    seesawCenterPart N₁ H₂ = N₁ ⊓ H₂ ⊓ centralizer (H₂ : Set G) := by
  rw [seesawCenterPart, map_subtype_center, inf_assoc]

end Subgroups

section Seesaw

variable {G : Type uG} [Group G] {A H₁ N₁ H₂ N₂ : Subgroup G}
  (h₁ : IsSpecialPair A H₁ N₁) (h₂ : IsSpecialPair A H₂ N₂) (hH : H₁ ≤ H₂) (hN : N₂ ≤ N₁)

/-! ### Part (1) -/

include h₂ in
/-- Kaplan–Lapid–Zou, Lemma 3.16 (1): `N₁' = N₁ ∩ H₂` and `N₂` commute, since `N₂` centralizes
`H₂`. -/
theorem IsSpecialPair.inf_le_centralizer_of_le_left :
    N₁ ⊓ H₂ ≤ centralizer (N₂ : Set G) :=
  fun x hx _ hn => (h₂.le_centralizer hn x hx.2).symm

include h₂ hN in
/-- Kaplan–Lapid–Zou, Lemma 3.16 (1): `N₁' ∩ N₂ = N₂ ∩ H₂ = Z(N₁') ∩ Z(N₂)`. -/
theorem IsSpecialPair.inf_inf_eq_of_le :
    N₁ ⊓ H₂ ⊓ N₂ = H₂ ⊓ N₂ ∧
      H₂ ⊓ N₂ = (center ↥(N₁ ⊓ H₂)).map (N₁ ⊓ H₂).subtype ⊓ (center N₂).map N₂.subtype := by
  refine ⟨by rw [inf_comm N₁ H₂, inf_assoc, inf_eq_right.mpr hN], ?_⟩
  refine le_antisymm (fun x hx => ?_) (fun x hx => ?_)
  · refine ⟨(map_subtype_center _).ge ⟨⟨hN hx.2, hx.1⟩, fun y hy => ?_⟩,
      (map_subtype_center _).ge ⟨hx.2, h₂.inf_le_centralizer_right hx⟩⟩
    exact h₂.le_centralizer hx.2 y hy.2
  · exact ⟨((map_subtype_center _).le hx.1).1.2, ((map_subtype_center _).le hx.2).1⟩

/-! ### Part (2) -/

include h₁ hH in
/-- Kaplan–Lapid–Zou, Lemma 3.16 (2): `(H₁, N₁')` is a special pair in `H₂`. This is the
Library's `IsSpecialPair.subgroupOf` (Lemma 3.9 (8)) for `(H₁, N₁)` and `G' = H₂ ⊇ H₁`, since
`N₁' ∩ H₂ = N₁ ∩ H₂`. -/
theorem IsSpecialPair.isSpecialPair_inf_of_le :
    IsSpecialPair (A.subgroupOf H₂) (H₁.subgroupOf H₂) ((N₁ ⊓ H₂).subgroupOf H₂) := by
  rw [inf_subgroupOf_right]
  exact h₁.subgroupOf (Or.inl hH)

include hH in
/-- Kaplan–Lapid–Zou, Lemma 3.16 (2): `H₁ ∩ N₁' = H₁ ∩ N₁`. -/
theorem inf_inf_eq_inf_of_le : H₁ ⊓ (N₁ ⊓ H₂) = H₁ ⊓ N₁ := by
  rw [inf_comm N₁ H₂, ← inf_assoc, inf_eq_left.mpr hH]

variable (hAc : A ≤ center G) [IsCyclic A] [Finite A]

include h₁ hH hAc in
/-- Kaplan–Lapid–Zou, Lemma 3.16 (2): for `A` central, finite and cyclic,
`Z(N₁') = N₁'' (N₁ ∩ H₁)`, where `N₁'' = N₁ ∩ Z(H₂)`. It is (3.9f) (the Library's
`IsSpecialPair.center_eq`) for the special pair `(H₁, N₁')` in `H₂`. -/
theorem IsSpecialPair.center_inf_eq_of_le :
    (center ↥(N₁ ⊓ H₂)).map (N₁ ⊓ H₂).subtype =
      (seesawCenterPart N₁ H₂) ⊔ (H₁ ⊓ N₁) := by
  have hAH : A ≤ H₂ := h₁.le_left.trans hH
  have hAc' : A.subgroupOf H₂ ≤ center H₂ := fun x hx => Subgroup.mem_center_iff.mpr fun y =>
    Subtype.ext (Subgroup.mem_center_iff.mp (hAc hx) y)
  have : IsCyclic (A.subgroupOf H₂) := (Subgroup.subgroupOfEquivOfLe hAH).isCyclic.mpr ‹_›
  have : Finite (A.subgroupOf H₂) :=
    Finite.of_equiv _ (Subgroup.subgroupOfEquivOfLe hAH).symm.toEquiv
  have key := congrArg (Subgroup.map H₂.subtype)
    ((h₁.isSpecialPair_inf_of_le hH).center_eq hAc')
  rw [Subgroup.map_sup, Subgroup.map_inf_eq _ _ _ H₂.subtype_injective,
    Subgroup.map_inf_eq _ _ _ H₂.subtype_injective, subgroupOf_map_subtype,
    subgroupOf_map_subtype, inf_eq_left.mpr (inf_le_right : N₁ ⊓ H₂ ≤ H₂),
    inf_eq_left.mpr hH, inf_inf_eq_inf_of_le hH, inf_assoc,
    inf_eq_right.mpr (Subgroup.map_subtype_le (center H₂))] at key
  rw [← key, map_subtype_center, map_subtype_center, Subgroup.map_inf_eq _ _ _
    H₂.subtype_injective, subgroupOf_map_subtype, inf_eq_left.mpr (inf_le_right : N₁ ⊓ H₂ ≤ H₂)]
  ext x
  refine ⟨fun hx => ⟨hx.1, ⟨⟨x, hx.1.2⟩, fun y hy => Subtype.ext (hx.2 y hy), rfl⟩⟩,
    fun hx => ⟨hx.1, ?_⟩⟩
  obtain ⟨y, hy, rfl⟩ := hx.2
  intro z hz
  exact congrArg Subtype.val (hy ⟨z, hz.2⟩ (Subgroup.mem_subgroupOf.mpr hz))

omit hAc [IsCyclic A] [Finite A]

/-! ### Part (3) -/

include h₂ hN in
/-- Kaplan–Lapid–Zou, proof of Lemma 3.16 (3): `N₂ ∩ H₂ ≤ N₁''`, since `N₂` centralizes `H₂`. -/
theorem IsSpecialPair.inf_le_inf_center_of_le :
    H₂ ⊓ N₂ ≤ seesawCenterPart N₁ H₂ :=
  fun _ hx => ⟨hN hx.2, (map_subtype_center _).ge ⟨hx.1, h₂.le_centralizer hx.2⟩⟩

include h₁ h₂ in
/-- Kaplan–Lapid–Zou, Lemma 3.16 (3): for `A` normal, `(H₂, N''₁,₂)` is a special pair in `G`,
where `N''₁,₂ = N₁'' N₂` and `N₁'' = N₁ ∩ Z(H₂)`. It is the Library's `IsSpecialPair.of_le`
(Lemma 3.9 (3)) for `(H₂, N₂)`, applied to `N₂ ≤ N''₁,₂ ≤ maxSpecial A H₂`: the factor `N₁''`
centralizes `H₂` and lies in `N₁`, whose commutators with `G` lie in `A`
(`IsSpecialPair.le_centralPreimage` for `(H₁, N₁)`), so `N₁'' ≤ maxSpecial A H₂`; the factor
`N₂` lies in `maxSpecial A H₂` by `IsSpecialPair.le_maxSpecial`. -/
theorem IsSpecialPair.isSpecialPair_sup_of_le [A.Normal] :
    IsSpecialPair A H₂ (seesawSubgroup N₁ H₂ N₂) :=
  h₂.of_le le_sup_right (sup_le (le_inf (fun _ hx => ((map_subtype_center _).le hx.2).2)
    (inf_le_left.trans h₁.le_centralPreimage)) h₂.le_maxSpecial)

include h₂ hN in
/-- Kaplan–Lapid–Zou, Lemma 3.16 (3), (3.17a), first equality: `H₂ ∩ N''₁,₂ = N₁''`. -/
theorem IsSpecialPair.inf_sup_eq_of_le :
    H₂ ⊓ (seesawSubgroup N₁ H₂ N₂) = seesawCenterPart N₁ H₂ := by
  have := normal_of_commutator_mem_le h₂.commutator_mem h₂.le_right
  have hH₂ : seesawCenterPart N₁ H₂ ≤ H₂ :=
    inf_le_right.trans (Subgroup.map_subtype_le _)
  refine le_antisymm (fun x hx => ?_) (le_inf hH₂ le_sup_left)
  obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx.2
  have hbH : b ∈ H₂ := by
    have := H₂.mul_mem (H₂.inv_mem (hH₂ ha)) hx.1
    rwa [inv_mul_cancel_left] at this
  exact Subgroup.mul_mem _ ha (h₂.inf_le_inf_center_of_le hN ⟨hbH, hb⟩)

/-- Kaplan–Lapid–Zou, Lemma 3.16 (3), (3.17a), second equality: `N₁'' = Z(H₂) ∩ N₁'`. -/
theorem inf_map_center_eq_inf_inf :
    seesawCenterPart N₁ H₂ = (center H₂).map H₂.subtype ⊓ (N₁ ⊓ H₂) := by
  unfold seesawCenterPart
  rw [inf_comm, inf_comm N₁, ← inf_assoc,
    inf_eq_left.mpr (Subgroup.map_subtype_le (center H₂))]

/-- Kaplan–Lapid–Zou, proof of Lemma 3.16 (3): `Z_{N₁''}(G) = Z_{N₁'}(G)`. -/
theorem inf_map_center_inf_center_eq :
    seesawCenterPart N₁ H₂ ⊓ center G = N₁ ⊓ H₂ ⊓ center G := by
  refine le_antisymm (inf_le_inf_right _ (inf_le_inf_left _ (Subgroup.map_subtype_le _)))
    (fun x hx => ⟨⟨hx.1.1, (map_subtype_center _).ge ⟨hx.1.2, fun y _ => ?_⟩⟩, hx.2⟩)
  exact Subgroup.mem_center_iff.mp hx.2 y

include h₂ hN in
/-- Kaplan–Lapid–Zou, proof of Lemma 3.16 (3): `Z_G(N₁'') = N₂ H₂`. -/
theorem IsSpecialPair.centralizer_inf_center_eq_of_le :
    centralizer ((seesawCenterPart N₁ H₂) : Set G) = N₂ ⊔ H₂ := by
  refine le_antisymm ?_ (sup_le (fun n hn x hx => ?_) (fun y hy x hx => ?_))
  · rw [← h₂.centralizer_inf]
    exact Subgroup.centralizer_le (h₂.inf_le_inf_center_of_le hN)
  · exact h₂.le_centralizer hn x (Subgroup.map_subtype_le _ hx.2)
  · exact (((map_subtype_center _).le hx.2).2 y hy).symm

variable (hAc : A ≤ center G) [IsCyclic A] [Finite A]

include h₁ h₂ hN hAc in
/-- Kaplan–Lapid–Zou, Lemma 3.16 (3), (3.17a), third and fourth equalities: for `A` central,
finite and cyclic, `N₁'' = Z_{N₁''}(G) (N₂ ∩ H₂) = Z_{N₁'}(G) (N₂ ∩ H₂)`. By Lemma 3.9 (4) for
`(H₁, N₁)` and `N₁'' ≤ N₁` (the Library's `IsSpecialPair.index_centralizer_eq_relIndex_center`),
`[G : Z_G(N₁'')] = [N₁'' : Z_{N₁''}(G)]`; by (3.9e) for `(H₂, N₂)` (the Library's
`IsSpecialPair.index_sup_eq`) and `Z_G(N₁'') = N₂ H₂`, this is `[N₂ ∩ H₂ : Z_{N₂ ∩ H₂}(G)]`. -/
theorem IsSpecialPair.inf_center_eq_sup_inf_of_le :
    seesawCenterPart N₁ H₂ =
        (seesawCenterPart N₁ H₂ ⊓ center G) ⊔ (H₂ ⊓ N₂) ∧
      seesawCenterPart N₁ H₂ = (N₁ ⊓ H₂ ⊓ center G) ⊔ (H₂ ⊓ N₂) := by
  have hidx : (center G).relIndex (seesawCenterPart N₁ H₂) =
      (center G).relIndex (H₂ ⊓ N₂) := by
    rw [← h₁.index_centralizer_eq_relIndex_center hAc inf_le_left,
      h₂.centralizer_inf_center_eq_of_le hN, (h₂.index_sup_eq hAc).2]
  have hne : (center G).relIndex (H₂ ⊓ N₂) ≠ 0 := by
    rw [← (h₂.index_sup_eq hAc).2]
    exact ne_zero_of_dvd_ne_zero h₂.index_ne_zero (Subgroup.index_dvd_of_le le_sup_right)
  have h := eq_inf_center_sup_of_relIndex_eq (h₂.inf_le_inf_center_of_le hN) hidx hne
  exact ⟨h, h.trans (by rw [inf_map_center_inf_center_eq])⟩

include h₂ hN hAc in
/-- Kaplan–Lapid–Zou, Lemma 3.16 (3), (3.17b), first equality: for `A` central, finite and
cyclic, `Z_{N''₁,₂}(G) = Z_{N₁}(G)`. The proof uses the second equality
`Z_{N₁}(G) = Z_{N₂}(G) Z_{N₁'}(G)`, the Library's `IsSpecialPair.inf_center_eq_sup_of_le` for
`(H₂, N₂)`. -/
theorem IsSpecialPair.sup_inf_center_eq_of_le :
    (seesawSubgroup N₁ H₂ N₂) ⊓ center G = N₁ ⊓ center G := by
  refine le_antisymm (inf_le_inf_right _ (sup_le inf_le_left hN)) ?_
  rw [h₂.inf_center_eq_sup_of_le hN hAc]
  refine sup_le (inf_le_inf_right _ le_sup_right) ?_
  rw [inf_comm H₂ N₁, ← inf_map_center_inf_center_eq]
  exact inf_le_inf_right _ le_sup_left

omit hAc [IsCyclic A] [Finite A]

/-! ### Part (4) -/

include h₂ hN in
/-- Kaplan–Lapid–Zou, Lemma 3.16 (4): `N'₁,₂ = N₁' N₂` is coisotropic in `N₁`,
`Z_{N₁}(N'₁,₂) = Z(N'₁,₂)`. -/
theorem IsSpecialPair.inf_centralizer_sup_eq_of_le :
    N₁ ⊓ centralizer (((N₁ ⊓ H₂) ⊔ N₂ : Subgroup G) : Set G) =
      (center ↥((N₁ ⊓ H₂) ⊔ N₂)).map ((N₁ ⊓ H₂) ⊔ N₂).subtype := by
  rw [map_subtype_center]
  refine le_antisymm (fun x hx => ⟨?_, hx.2⟩) (inf_le_inf_right _ (sup_le inf_le_left hN))
  have := normal_of_commutator_mem_le h₂.commutator_mem h₂.le_right
  have hx' : x ∈ N₂ ⊔ H₂ := by
    rw [← h₂.centralizer_inf]
    exact Subgroup.centralizer_le (SetLike.coe_subset_coe.mpr
      (inf_le_right.trans le_sup_right : H₂ ⊓ N₂ ≤ (N₁ ⊓ H₂) ⊔ N₂)) hx.2
  rw [sup_comm] at hx'
  obtain ⟨y, hy, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx'
  have hyN : y ∈ N₁ := by
    have := N₁.mul_mem hx.1 (N₁.inv_mem (hN hn))
    rwa [mul_inv_cancel_right] at this
  exact Subgroup.mul_mem_sup ⟨hyN, hy⟩ hn

include h₂ in
/-- Kaplan–Lapid–Zou, Lemma 3.16 (4), (3.17c), first equality: `Z(N'₁,₂) = Z(N₁') Z(N₂)`, since
`N₁'` and `N₂` commute. -/
theorem IsSpecialPair.center_sup_eq_sup_center_of_le :
    (center ↥((N₁ ⊓ H₂) ⊔ N₂)).map ((N₁ ⊓ H₂) ⊔ N₂).subtype =
      (center ↥(N₁ ⊓ H₂)).map (N₁ ⊓ H₂).subtype ⊔ (center N₂).map N₂.subtype := by
  have hc := h₂.inf_le_centralizer_of_le_left (N₁ := N₁)
  have := normal_of_commutator_mem_le h₂.commutator_mem h₂.le_right
  refine le_antisymm (fun x hx => ?_) (sup_le (fun x hx => ?_) (fun x hx => ?_))
  · obtain ⟨hxS, hxc⟩ := (map_subtype_center _).le hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hxS
    refine Subgroup.mul_mem_sup ((map_subtype_center _).ge ⟨ha, fun y hy => ?_⟩)
      ((map_subtype_center _).ge ⟨hb, fun y hy => ?_⟩)
    · have e : y * (a * b) = a * b * y := hxc y (Subgroup.mem_sup_left hy)
      have hby : b * y = y * b := hc hy b hb
      have h' : y * a * b = a * y * b := by
        rw [mul_assoc, e, mul_assoc, hby, ← mul_assoc]
      exact mul_right_cancel h'
    · have e : y * (a * b) = a * b * y := hxc y (Subgroup.mem_sup_right hy)
      have hya : y * a = a * y := hc ha y hy
      have h' : a * (y * b) = a * (b * y) := by
        rw [← mul_assoc, ← hya, mul_assoc, e, mul_assoc]
      exact mul_left_cancel h'
  · obtain ⟨hxS, hxc⟩ := (map_subtype_center _).le hx
    exact (map_subtype_center _).ge ⟨Subgroup.mem_sup_left hxS,
      mem_centralizer_sup hxc fun y hy => hc hxS y hy⟩
  · obtain ⟨hxS, hxc⟩ := (map_subtype_center _).le hx
    exact (map_subtype_center _).ge ⟨Subgroup.mem_sup_right hxS,
      mem_centralizer_sup (fun y hy => (hc hy x hxS).symm) hxc⟩

variable (hAc : A ≤ center G) [IsCyclic A] [Finite A]

include h₁ h₂ hH hN hAc in
/-- Kaplan–Lapid–Zou, Lemma 3.16 (4), (3.17c), second equality: for `A` central, finite and
cyclic, `Z(N'₁,₂) = Z(N₁) (N₂ ∩ H₂)`. -/
theorem IsSpecialPair.center_sup_eq_center_sup_inf_of_le :
    (center ↥((N₁ ⊓ H₂) ⊔ N₂)).map ((N₁ ⊓ H₂) ⊔ N₂).subtype =
      (center N₁).map N₁.subtype ⊔ (H₂ ⊓ N₂) := by
  have hZ : N₁ ⊓ center G ≤ (center N₁).map N₁.subtype := fun x hx =>
    (map_subtype_center _).ge ⟨hx.1, fun y _ => Subgroup.mem_center_iff.mp hx.2 y⟩
  have hZ₁ : H₁ ⊓ N₁ ≤ (center N₁).map N₁.subtype := by
    rw [h₁.center_eq hAc]
    exact le_sup_right
  have hZ₂ : H₂ ⊓ N₂ ≤ (center N₂).map N₂.subtype := fun x hx =>
    (map_subtype_center _).ge ⟨hx.2, h₂.inf_le_centralizer_right hx⟩
  refine le_antisymm ?_ (sup_le (fun x hx => ?_) ?_)
  · rw [h₂.center_sup_eq_sup_center_of_le, h₁.center_inf_eq_of_le hH hAc,
      (h₁.inf_center_eq_sup_inf_of_le h₂ hN hAc).2, h₂.center_eq hAc]
    exact sup_le (sup_le (sup_le (le_sup_of_le_left ((inf_le_inf_right _ inf_le_left).trans hZ))
      le_sup_right) (le_sup_of_le_left hZ₁))
      (sup_le (le_sup_of_le_left ((inf_le_inf_right _ hN).trans hZ)) le_sup_right)
  · rw [← h₂.inf_centralizer_sup_eq_of_le hN]
    obtain ⟨hx₁, hx₂⟩ := (map_subtype_center _).le hx
    exact ⟨hx₁, Subgroup.centralizer_le (show (((N₁ ⊓ H₂) ⊔ N₂ : Subgroup G) : Set G) ⊆
      ((N₁ : Subgroup G) : Set G) from sup_le inf_le_left hN) hx₂⟩
  · rw [h₂.center_sup_eq_sup_center_of_le]
    exact le_sup_of_le_right hZ₂

end Seesaw

end Langlands.KazhdanPatterson
