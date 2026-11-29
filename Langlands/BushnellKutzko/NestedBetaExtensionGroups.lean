import Langlands.BushnellKutzko.NestedStratumGroups
import Langlands.BushnellKutzko.RadicalFiltrationProof
import Langlands.BushnellKutzko.RepresentationIntertwining

/-!
# Indices, conjugation bounds and intersections for nested simple strata
-/

noncomputable section

open ValuativeRel
open scoped Pointwise

namespace Langlands.BushnellKutzko

universe uF uV

section Index

variable {G : Type*} [Group G]

/-- If `Γ = U P` and `P ∩ U = Q`, then `(Γ : P) = (U : Q)`: the map `u Q ↦ u P` is a bijection of
coset spaces. -/
theorem index_subgroupOf_eq_of_forall_mul {Γ P U Q : Subgroup G} (hUΓ : U ≤ Γ) (hQP : Q ≤ P)
    (hPU : ∀ x ∈ P, x ∈ U → x ∈ Q) (hΓ : ∀ γ ∈ Γ, ∃ u ∈ U, ∃ p ∈ P, γ = u * p) :
    (P.subgroupOf Γ).index = (Q.subgroupOf U).index := by
  let f : U ⧸ Q.subgroupOf U → Γ ⧸ P.subgroupOf Γ :=
    Quotient.map' (Subgroup.inclusion hUΓ) fun a b hab => by
      rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf] at hab ⊢
      exact hQP hab
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      induction a using QuotientGroup.induction_on with
      | H a =>
        induction b using QuotientGroup.induction_on with
        | H b =>
          change ((Subgroup.inclusion hUΓ a : Γ) : Γ ⧸ P.subgroupOf Γ) =
            ((Subgroup.inclusion hUΓ b : Γ) : Γ ⧸ P.subgroupOf Γ) at hab
          rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at hab
          rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
          exact hPU _ hab (U.mul_mem (U.inv_mem a.2) b.2)
    · intro c
      induction c using QuotientGroup.induction_on with
      | H γ =>
        obtain ⟨u, hu, p, hp, hγ⟩ := hΓ γ γ.2
        refine ⟨((⟨u, hu⟩ : U) : U ⧸ Q.subgroupOf U), ?_⟩
        change ((Subgroup.inclusion hUΓ ⟨u, hu⟩ : Γ) : Γ ⧸ P.subgroupOf Γ) = γ
        rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
        simpa [hγ] using hp
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm

end Index

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type uV} [AddCommGroup V] [Module F V]

local notation "G" => (Module.End F V)ˣ
local notation "A" => Module.End F V

/-- Conjugation by a fixed unit moves sufficiently deep units into any given level `U^k(𝔄)`. -/
theorem LatticeChain.exists_conj_mem_unitFiltration (L : LatticeChain 𝒪[F] F V) (y : G)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ g ∈ L.unitFiltration m, y * g * y⁻¹ ∈ L.unitFiltration k := by
  have hex (x : A) : ∃ a : ℤ, x ∈ L.endFiltration a := by
    by_cases hx : x = 0
    · exact ⟨0, hx ▸ zero_mem _⟩
    · exact ((radicalFiltration F V L).2.2.2.2 x hx).1
  obtain ⟨a, ha⟩ := hex (y : A)
  obtain ⟨b, hb⟩ := hex ((y⁻¹ : G) : A)
  refine ⟨(k - a - b).toNat + 1, by omega, fun g hg => ?_⟩
  have h1 : (y : A) * ((g : A) - 1) * ((y⁻¹ : G) : A) ∈
      L.endFiltration (a + (((k - a - b).toNat + 1 : ℕ) : ℤ) + b) :=
    L.mul_mem_endFiltration (L.mul_mem_endFiltration ha hg.2.2) hb
  have h2 : (y : A) * ((g : A) - 1) * ((y⁻¹ : G) : A) ∈ L.endFiltration (k : ℕ) :=
    L.endFiltration_antitone (by omega) h1
  obtain ⟨u, hu, hu'⟩ := L.exists_mem_unitFiltration hk h2
  have : u = y * g * y⁻¹ := by
    apply Units.ext
    rw [hu', mul_sub, sub_mul, mul_one, Units.mul_inv, add_sub_cancel]
    rfl
  exact this ▸ hu

/-- A subgroup `K` with `U^k(𝔄) ≤ K ≤ U¹(𝔄)` meets every conjugate `y⁻¹ K y` in a subgroup of
finite index in `K`. -/
theorem intertwiningDomain_finiteIndex_of_le (L : LatticeChain 𝒪[F] F V) {K : Subgroup G}
    (hK1 : K ≤ L.unitFiltration 1) {k : ℕ} (hk : 1 ≤ k) (hKk : L.unitFiltration k ≤ K)
    (y : G) : ((intertwiningDomain K K y).subgroupOf K).FiniteIndex := by
  obtain ⟨m, hm, hconj⟩ := L.exists_conj_mem_unitFiltration y hk
  have hle : L.unitFiltration m ⊓ K ≤ intertwiningDomain K K y :=
    fun h hh => ⟨hKk (hconj h hh.1), hh.2⟩
  have h1 : (L.unitFiltration m).relIndex (L.unitFiltration 1) ≠ 0 :=
    L.relIndex_unitFiltration_one_ne_zero hm
  have h2 : (L.unitFiltration m).relIndex K ≠ 0 :=
    fun h0 => h1 (Subgroup.relIndex_eq_zero_of_le_right hK1 h0)
  have h3 : (L.unitFiltration m ⊓ K).relIndex K ≠ 0 := by rwa [Subgroup.inf_relIndex_right]
  exact ⟨relIndex_ne_zero_of_le_left hle h3⟩

/-- `J(β, 𝔄) ∩ U¹(𝔄) = J¹(β, 𝔄)` for a simple stratum of depth zero: both groups are the
intersections of `𝔍(β, 𝔄)` with the unit groups. -/
theorem mem_simpleJGroup_one_of_mem_simpleJ (S : Stratum 𝒪[F] F V) (h0 : S.r = 0)
    (hS : S.IsSimple) (q : S.DefiningSequenceChoice) {g : G}
    (hg : g ∈ simpleJ S.chain S.n S.b q.tail) (hg1 : g ∈ S.chain.unitFiltration 1) :
    g ∈ simpleJGroup S.chain S.n S.b q.tail 1 := by
  have hcar := ((simpleStratumGroupProperties F V S h0 hS q).1 0).2
  have hg' : g ∈ ((simpleJGroup S.chain S.n S.b q.tail 0 : Subgroup G) : Set G) := hg
  rw [hcar] at hg'
  exact Subgroup.subset_closure ⟨hg1, hg'.2⟩

end Langlands.BushnellKutzko
