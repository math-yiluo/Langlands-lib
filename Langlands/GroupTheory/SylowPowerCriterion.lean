import Mathlib.GroupTheory.Sylow

/-!
# A criterion for a unique Sylow subgroup

If a group `M` has a `p`-subgroup `Q` such that every element of `M` has a power `x ^ m` in `Q`
with `m` prime to `p`, then every Sylow `p`-subgroup of `M` is `Q`: an element of a Sylow
subgroup has `p`-power order, so it is a power of `x ^ m`. In particular `M` has at most one
Sylow `p`-subgroup. Conversely a finite group with a unique Sylow `p`-subgroup has such
exponents. The section `Action` states both directions for the image of a subgroup of a group
acting on a set in the permutations of that set.
-/
namespace Langlands.GroupTheory

variable {M : Type*} [Group M] {p : ℕ} [hp : Fact p.Prime]

/-- An element of `p`-power order whose `m`-th power lies in a subgroup `Q`, for `m` prime to
`p`, lies in `Q`. -/
theorem mem_of_pow_mem_of_coprime {Q : Subgroup M} {y : M} {k m : ℕ} (hy : y ^ p ^ k = 1)
    (hm : m.Coprime p) (hQ : y ^ m ∈ Q) : y ∈ Q := by
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp.out).mp (orderOf_dvd_of_pow_eq_one hy)
  have hcop : m.Coprime (orderOf y) := hj ▸ hm.pow_right j
  obtain ⟨n, hn⟩ := exists_pow_eq_self_of_coprime hcop
  rw [← hn]
  exact Q.pow_mem hQ n

/-- **Sylow subgroups through a `p`-subgroup absorbing prime-to-`p` powers.** If `Q` is a
`p`-subgroup of `M` and every element of `M` has a power `x ^ m ∈ Q` with `m` prime to `p`, then
every Sylow `p`-subgroup of `M` equals `Q`. -/
theorem sylow_eq_of_forall_pow_mem (Q : Subgroup M) (hQ : IsPGroup p Q)
    (h : ∀ x : M, ∃ m, m.Coprime p ∧ x ^ m ∈ Q) (S : Sylow p M) : (S : Subgroup M) = Q := by
  refine (S.is_maximal' hQ fun y hy => ?_).symm
  obtain ⟨m, hm, hmQ⟩ := h y
  obtain ⟨k, hk⟩ := S.isPGroup' ⟨y, hy⟩
  exact mem_of_pow_mem_of_coprime (congrArg Subtype.val hk) hm hmQ

/-- Under the hypotheses of `sylow_eq_of_forall_pow_mem`, `M` has at most one Sylow
`p`-subgroup. -/
theorem subsingleton_sylow_of_forall_pow_mem (Q : Subgroup M) (hQ : IsPGroup p Q)
    (h : ∀ x : M, ∃ m, m.Coprime p ∧ x ^ m ∈ Q) : Subsingleton (Sylow p M) :=
  ⟨fun S T => Sylow.ext ((sylow_eq_of_forall_pow_mem Q hQ h S).trans
    (sylow_eq_of_forall_pow_mem Q hQ h T).symm)⟩

/-- A finite group with a unique Sylow `p`-subgroup `S` has exponents `m` prime to `p` and `p ^ j`
with `g ^ m ∈ S` for every `g` and `g ^ p ^ j = 1` for every `g ∈ S`: take for `m` the index of
`S`, which is normal, and for `p ^ j` its order. -/
theorem exists_pow_mem_of_subsingleton_sylow [Finite M] [Subsingleton (Sylow p M)] :
    ∃ (S : Subgroup M) (m j : ℕ), m.Coprime p ∧ (∀ g : M, g ^ m ∈ S) ∧
      ∀ g ∈ S, g ^ p ^ j = 1 := by
  obtain ⟨S⟩ : Nonempty (Sylow p M) := inferInstance
  have : (S : Subgroup M).Normal := Sylow.normal_of_subsingleton S
  obtain ⟨j, hj⟩ := IsPGroup.iff_card.mp S.isPGroup'
  refine ⟨S, (S : Subgroup M).index, j,
    Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp.out).2 S.not_dvd_index),
    fun g => Subgroup.pow_index_mem _ g, fun g hg => ?_⟩
  have h1 := pow_card_eq_one' (G := (S : Subgroup M)) (x := ⟨g, hg⟩)
  rw [hj] at h1
  exact congrArg Subtype.val h1

section Action

variable {Γ H α : Type*} [Group Γ] [Group H] [MulAction H α]

/-- Let `H` act on a finite set `α` and `G ≤ H`, and suppose the image `M` of `G` in the
permutations of `α` has a unique Sylow `p`-subgroup. For a homomorphism `ρ : Γ →* H` and a
subgroup `I` of `Γ` with `ρ I ≤ G` there are a subgroup `P` of `Γ` and exponents `m` prime to `p`
and `p ^ j` such that `y ^ m ∈ P` for `y ∈ I` and `ρ (y ^ p ^ j)` acts trivially for `y ∈ P`:
`P` is the preimage of the Sylow subgroup of `M`. -/
theorem exists_pow_mem_of_subsingleton_sylow_map [Finite α] (ρ : Γ →* H) (G : Subgroup H)
    (I : Subgroup Γ) (hI : ∀ y ∈ I, ρ y ∈ G)
    [Subsingleton (Sylow p (G.map (MulAction.toPermHom H α)))] :
    ∃ (P : Subgroup Γ) (m j : ℕ), m.Coprime p ∧ (∀ y ∈ I, y ^ m ∈ P) ∧
      ∀ y ∈ P, ∀ a : α, ρ (y ^ p ^ j) • a = a := by
  obtain ⟨S, m, j, hm, hSm, hSj⟩ :=
    exists_pow_mem_of_subsingleton_sylow (p := p) (M := G.map (MulAction.toPermHom H α))
  refine ⟨(S.map (G.map (MulAction.toPermHom H α)).subtype).comap
    ((MulAction.toPermHom H α).comp ρ), m, j, hm, fun y hy => ?_, ?_⟩
  · let q : G.map (MulAction.toPermHom H α) :=
      ⟨MulAction.toPermHom H α (ρ y), Subgroup.mem_map_of_mem _ (hI y hy)⟩
    exact ⟨q ^ m, hSm q,
      (map_pow _ q m).trans (map_pow ((MulAction.toPermHom H α).comp ρ) y m).symm⟩
  · rintro y ⟨q, hq, hqy⟩ a
    have h1 : MulAction.toPermHom H α (ρ (y ^ p ^ j)) = 1 := by
      rw [map_pow, map_pow]
      change _ = ((1 : G.map (MulAction.toPermHom H α)) : Equiv.Perm α)
      rw [← hSj q hq, Subgroup.coe_pow]
      exact congrArg (· ^ p ^ j) hqy.symm
    exact Equiv.Perm.ext_iff.1 h1 a

/-- Let `H` act on `α` and `G ≤ H`. If `Q ≤ G` is a subgroup whose elements act through
`p`-power order, `g ^ p ^ j` acting trivially for `g ∈ Q`, and every `g ∈ G` has a power
`g ^ m ∈ Q` with `m` prime to `p`, then the image of `G` in the permutations of `α` has at most one
Sylow `p`-subgroup. -/
theorem subsingleton_sylow_map_of_forall_pow_mem (G : Subgroup H) (Q : Subgroup G) {m j : ℕ}
    (hm : m.Coprime p) (hQm : ∀ g : G, g ^ m ∈ Q)
    (hQj : ∀ g ∈ Q, ∀ a : α, ((g : H) ^ p ^ j) • a = a) :
    Subsingleton (Sylow p (G.map (MulAction.toPermHom H α))) := by
  refine subsingleton_sylow_of_forall_pow_mem
    (((Q.map G.subtype).map (MulAction.toPermHom H α)).subgroupOf
      (G.map (MulAction.toPermHom H α))) ?_ ?_
  · rintro ⟨⟨π, hπ⟩, hπQ⟩
    obtain ⟨_, ⟨g, hg, rfl⟩, hgπ⟩ := hπQ
    have h : π ^ p ^ j = 1 := by
      have hgπ' : MulAction.toPermHom H α (G.subtype g) = π := hgπ
      rw [← hgπ', ← map_pow]
      exact Equiv.Perm.ext fun a => hQj g hg a
    exact ⟨j, Subtype.ext (Subtype.ext h)⟩
  · rintro ⟨π, hπ⟩
    obtain ⟨g, hg, rfl⟩ := hπ
    refine ⟨m, hm, G.subtype (⟨g, hg⟩ ^ m), ⟨_, hQm ⟨g, hg⟩, rfl⟩, ?_⟩
    rw [map_pow, map_pow]
    rfl

end Action

end Langlands.GroupTheory
