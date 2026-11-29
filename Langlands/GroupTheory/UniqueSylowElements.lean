import Langlands.GroupTheory.UniqueSylow

/-!
# Elements annihilated by a power of `p` and a unique Sylow subgroup

Let `p` be a natural number. In a group `H` with a unique Sylow `p`-subgroup `P`, the elements of
`P` are exactly the elements annihilated by some power of `p`: the `x` with `x ^ p ^ n = 1` for
some `n`. For a prime `p` these are the elements of `p`-power order. This module records the
consequence used for monodromy groups: if `H` is a subgroup of a group `G` normalized by a
subgroup `Q`, the elements of `Q` lying in `H` and annihilated by some power of `p` form a normal
subgroup of `Q`. It also records that multiplying by an element of a normal subgroup does not
change whether a power lies in that subgroup.
-/

namespace Langlands.GroupTheory

variable {p : ℕ}

/-- In a group with a unique Sylow `p`-subgroup `P`, an element `x` lies in `P` exactly when it is
annihilated by some power of `p`: `x ^ p ^ n = 1` for some `n`. -/
theorem mem_sylow_iff_exists_pow_eq_one {H : Type*} [Group H] [Subsingleton (Sylow p H)]
    (P : Sylow p H) (x : H) : x ∈ P ↔ ∃ n : ℕ, x ^ p ^ n = 1 := by
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := P.2 ⟨x, hx⟩
    exact ⟨n, congrArg Subtype.val hn⟩
  · rintro ⟨n, hn⟩
    have hz : IsPGroup p (Subgroup.zpowers x) := by
      rintro ⟨_, m, rfl⟩
      refine ⟨n, Subtype.ext ?_⟩
      change (x ^ m) ^ p ^ n = 1
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hn, one_zpow]
    exact le_sylow_of_subsingleton P hz (Subgroup.mem_zpowers x)

/-- **The elements of a normalized subgroup annihilated by a power of `p`.** Let `Q` and `H` be
subgroups of a group `G` such that `Q` normalizes `H` and `H` has a unique Sylow `p`-subgroup. The
elements `x` of `Q` that lie in `H` and satisfy `x ^ p ^ n = 1` for some `n` form a normal
subgroup of `Q`. -/
theorem exists_normal_subgroup_mem_iff_exists_pow {G : Type*} [Group G] (Q H : Subgroup G)
    [Subsingleton (Sylow p H)] (hnorm : ∀ g ∈ Q, ∀ x ∈ H, g * x * g⁻¹ ∈ H) :
    ∃ N : Subgroup Q, N.Normal ∧
      ∀ x : Q, x ∈ N ↔ (x : G) ∈ H ∧ ∃ n : ℕ, (x : G) ^ p ^ n = 1 := by
  obtain ⟨P⟩ : Nonempty (Sylow p H) := inferInstance
  have hmem : ∀ x : G, x ∈ (P : Subgroup H).map H.subtype ↔ x ∈ H ∧ ∃ n : ℕ, x ^ p ^ n = 1 := by
    intro x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨n, hn⟩ := (mem_sylow_iff_exists_pow_eq_one P y).mp hy
      exact ⟨y.2, n, congrArg Subtype.val hn⟩
    · rintro ⟨hx, n, hn⟩
      exact ⟨⟨x, hx⟩, (mem_sylow_iff_exists_pow_eq_one P _).mpr ⟨n, Subtype.ext hn⟩, rfl⟩
  refine ⟨((P : Subgroup H).map H.subtype).comap Q.subtype, ⟨fun x hx g => ?_⟩, fun x => ?_⟩
  · rw [Subgroup.mem_comap, hmem] at hx ⊢
    obtain ⟨hxH, n, hn⟩ := hx
    refine ⟨hnorm g g.2 x hxH, n, ?_⟩
    change ((g : G) * x * (g : G)⁻¹) ^ p ^ n = 1
    have hn' : (x : G) ^ p ^ n = 1 := hn
    rw [conj_pow, hn', mul_one, mul_inv_cancel]
  · rw [Subgroup.mem_comap, hmem]
    rfl

/-- If `v` lies in a normal subgroup `V` and `w ^ m` lies in `V`, then `(v * w) ^ m` lies in `V`:
the two powers have the same image in the quotient by `V`. -/
theorem mul_pow_mem_of_pow_mem {G : Type*} [Group G] (V : Subgroup G) [V.Normal] {v w : G}
    (hv : v ∈ V) {m : ℕ} (hw : w ^ m ∈ V) : (v * w) ^ m ∈ V := by
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, QuotientGroup.mk_mul,
    (QuotientGroup.eq_one_iff v).mpr hv, one_mul, ← QuotientGroup.mk_pow,
    QuotientGroup.eq_one_iff]
  exact hw

end Langlands.GroupTheory
