import Langlands.Representation.LadicMonodromy

/-!
# Continuous ℓ-adic representations are trivial on prime-to-ℓ elements near `1`

Let `ρ` be a continuous representation of a topological group `G` on a finite-dimensional
vector space over an ultrametric normed field `E`, and `ℓ` a natural number with
`0 < ‖(ℓ : E)‖ < 1`. Suppose every neighbourhood of `1` in `G` contains a normal subgroup of
finite index. Then some neighbourhood `U` of `1` has the following property: every `g ∈ U`
some prime-to-`ℓ` power of which enters every neighbourhood of `1` acts trivially
(`exists_mem_nhds_forall_eq_one_of_coprime_pow_mem`). This is the ℓ-adic half of the argument
of Serre–Tate, p. 515, and Laumon 1987, (2.1.2.2): a pro-`p` group with `p ≠ ℓ` acts through a
finite quotient. The proof uses the congruence subgroups `congruenceSubgroup` of
`Langlands.Representation.LadicMonodromy`: an element of level `2` whose prime-to-`ℓ` powers
lie at every level lies at every level (`mem_of_coprime_pow_mem`), hence acts trivially.

`image_finite_of_forall_eq_one` is the group-theoretic consequence used with it: a subgroup on
which `ρ` is trivial on the kernel of a homomorphism to a finite group has finite image.
-/

noncomputable section

namespace Langlands.LadicMonodromy

open Topology

/-- Let `ρ` be a continuous representation of `G` on a finite-dimensional space over an
ultrametric normed field `E` with `0 < ‖(ℓ : E)‖ < 1`, where every neighbourhood of `1` in `G`
contains a normal subgroup of finite index. Then there is a neighbourhood `U` of `1` such that
every `g ∈ U` having, in every neighbourhood of `1`, a power `g ^ m` with `m` prime to `ℓ`,
satisfies `ρ g = 1`. -/
theorem exists_mem_nhds_forall_eq_one_of_coprime_pow_mem
    {G : Type*} [Group G] [TopologicalSpace G]
    {E : Type*} [NontriviallyNormedField E] [IsUltrametricDist E]
    {V : Type*} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    {ℓ : ℕ} (hℓ0 : (ℓ : E) ≠ 0) (hℓ1 : ‖(ℓ : E)‖ < 1)
    (hN : ∀ U ∈ 𝓝 (1 : G), ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ (N : Set G) ⊆ U)
    (ρ : G →* Module.End E V)
    (hρ : @Continuous G (Module.End E V) _ (moduleTopology E (Module.End E V)) ρ) :
    ∃ U ∈ 𝓝 (1 : G), ∀ g ∈ U,
      (∀ W ∈ 𝓝 (1 : G), ∃ m : ℕ, Nat.Coprime ℓ m ∧ g ^ m ∈ W) → ρ g = 1 := by
  let b := Module.finBasis E V
  have hlam0 : 0 < ‖(ℓ : E)‖ := norm_pos_iff.mpr hℓ0
  let H : ℕ → Subgroup G := congruenceSubgroup b ρ hlam0 hℓ1.le hρ hN
  have hanti : ∀ j k, j ≤ k → H k ≤ H j := fun j k hjk g hg =>
    congruenceSet_antitone (norm_nonneg _) hℓ1.le hjk hg
  have hpowℓ : ∀ j, 1 ≤ j → ∀ g ∈ H j, g ^ ℓ ∈ H (j + 1) := fun j hj g hg =>
    pow_mem_congruenceSet_succ hℓ1 hj hg
  refine ⟨congruenceSet b ρ ‖(ℓ : E)‖ 2, congruenceSet_mem_nhds hρ hlam0 2,
    fun g hg hpow => ?_⟩
  apply eq_one_of_forall_mem_congruenceSet (b := b) (norm_nonneg _) hℓ1
  intro j
  obtain ⟨m, hm, hgm⟩ := hpow _ (congruenceSet_mem_nhds (b := b) hρ hlam0 j)
  exact mem_of_coprime_pow_mem (H := H) hanti hpowℓ hg hm hgm

/-- If a monoid homomorphism `ρ` is trivial on the elements of a subgroup `P` that lie in the
kernel of a homomorphism `φ` to a finite group, then `ρ` takes finitely many values on `P`. -/
theorem image_finite_of_forall_eq_one {G Q M : Type*} [Group G] [Group Q] [Finite Q] [Monoid M]
    (ρ : G →* M) (φ : G →* Q) (P : Subgroup G) (h : ∀ g ∈ P, φ g = 1 → ρ g = 1) :
    (ρ '' (P : Set G)).Finite := by
  classical
  let F : Q → M := fun q => if hq : ∃ g ∈ P, φ g = q then ρ hq.choose else 1
  refine (Set.finite_range F).subset ?_
  rintro _ ⟨g, hg, rfl⟩
  have hq : ∃ g' ∈ P, φ g' = φ g := ⟨g, hg, rfl⟩
  refine ⟨φ g, ?_⟩
  obtain ⟨hg'P, hg'φ⟩ := hq.choose_spec
  have h1 : ρ (hq.choose⁻¹ * g) = 1 := by
    refine h _ (P.mul_mem (P.inv_mem hg'P) hg) ?_
    rw [map_mul, map_inv, hg'φ, inv_mul_cancel]
  change (if hq : ∃ g' ∈ P, φ g' = φ g then ρ hq.choose else 1) = ρ g
  rw [dite_eq_left hq]
  calc ρ hq.choose = ρ hq.choose * ρ (hq.choose⁻¹ * g) := by rw [h1, mul_one]
    _ = ρ g := by rw [← map_mul, mul_inv_cancel_left]

end Langlands.LadicMonodromy
