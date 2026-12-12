import Langlands.Galois.Local.ResidueProjectionInertia
import Langlands.Galois.Local.TameFrobenius

/-! # Generators of prime-power images of local inertia -/

noncomputable section

namespace Langlands.GaloisCohomology.Local

open Filter IsLocalRing Topology ValuativeRel
open LocalGalois.SepClosed

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (Ω : Type*) [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

/-- A continuous image of absolute inertia in a discrete group is cyclic
when its elements have orders dividing powers of an integer coprime to the
residue characteristic. -/
theorem isCyclic_inertia_range_of_isPGroup {ℓ : ℕ}
    (hℓ : (ringChar 𝓀[K]).Coprime ℓ)
    {H : Type*} [Group H] [TopologicalSpace H] [DiscreteTopology H]
    (ρ : absoluteInertia K Ω →* H) (hρ : Continuous ρ) (hpow : IsPGroup ℓ ρ.range) :
    IsCyclic ρ.range := by
  let I := absoluteInertia K Ω
  have hker : (ρ.ker : Set I) ∈ 𝓝 (1 : I) := by
    change ρ ⁻¹' ({1} : Set H) ∈ 𝓝 (1 : I)
    exact (isOpen_discrete _).preimage hρ |>.mem_nhds (by simp)
  change (ρ.ker : Set I) ∈ 𝓝 (⟨1, I.one_mem⟩ : I) at hker
  rw [nhds_subtype_eq_comap] at hker
  obtain ⟨U, hU, hUker⟩ := Filter.mem_comap.mp hker
  obtain ⟨M, hM⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois U).mp hU
  let T := Ramification.Local.SepClosed.finiteTopologicalData K Ω M
  let _ : TopologicalSpace M := T.topology
  let _ : ValuativeRel M := T.valuativeRel
  have _ : IsNonarchimedeanLocalField M := T.localField
  have _ : ValuativeExtension K M := T.valuativeExtension
  let r : (Ω ≃ₐ[K] Ω) →* (M ≃ₐ[K] M) :=
    AlgEquiv.restrictNormalHom M.toIntermediateField
  let rI := Ramification.Local.SepClosed.absoluteInertiaRestriction K Ω M
  let r0 : I →* lowerRamificationGroup K M 0 :=
    (r.comp I.subtype).codRestrict _ fun x =>
      (Ramification.Local.lowerRamificationGroup_zero T K).ge (rI x).property
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[M]
  let θ := (inertiaToResidueUnits (K := K) hϖ).comp r0
  have hθ : θ.ker ≤ ρ.ker := by
    intro x hx
    have hx₀ : r0 x ∈ (inertiaToResidueUnits (K := K) hϖ).ker := hx
    rw [ker_inertiaToResidueUnits, Subgroup.mem_subgroupOf] at hx₀
    obtain ⟨a, ha⟩ := isPGroup_lowerRamificationGroup_one K M ⟨r x, hx₀⟩
    have hxa : x.val ^ ringChar 𝓀[K] ^ a ∈ r.ker := by
      rw [MonoidHom.mem_ker, map_pow]
      exact congrArg Subtype.val ha
    have hxU : x.val ^ ringChar 𝓀[K] ^ a ∈ U := by
      apply hM
      rwa [← IntermediateField.restrictNormalHom_ker]
    have haρ : ρ x ^ ringChar 𝓀[K] ^ a = 1 := by
      rw [← map_pow]
      exact hUker hxU
    obtain ⟨b, hb⟩ := hpow (ρ.rangeRestrict x)
    have hbρ : ρ x ^ ℓ ^ b = 1 := congrArg Subtype.val hb
    have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one haρ) (orderOf_dvd_of_pow_eq_one hbρ)
    rw [((hℓ.pow_left a).pow_right b).gcd_eq_one] at hd
    exact MonoidHom.mem_ker.mpr (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd))
  have : IsCyclic (I ⧸ θ.ker) :=
    isCyclic_of_injective (QuotientGroup.kerLift θ) (QuotientGroup.kerLift_injective θ)
  have hθ' : θ.ker ≤ (ρ.rangeRestrict).ker := by
    intro x hx
    exact MonoidHom.mem_ker.mpr (Subtype.ext (MonoidHom.mem_ker.mp (hθ hx)))
  let f := QuotientGroup.lift θ.ker ρ.rangeRestrict hθ'
  exact isCyclic_of_surjective f fun y => by
    obtain ⟨x, hx⟩ := y.property
    exact ⟨QuotientGroup.mk' θ.ker x, Subtype.ext hx⟩

/-- The image of `g` generates the range of the inertia action `ρ`. -/
def GeneratesInertiaRange {H : Type*} [Group H]
    (ρ : absoluteInertia K Ω →* H) (g : absoluteInertia K Ω) : Prop :=
  ∀ x : absoluteInertia K Ω, ∃ k : ℤ, ρ (g ^ k) = ρ x

/-- One inertia element generates the images in an inverse sequence of
discrete prime-power quotients. The compatibility required of the sequence
is inclusion of the successive kernels. -/
theorem exists_generator_inertia_ranges {ℓ : ℕ} (hℓ : (ringChar 𝓀[K]).Coprime ℓ)
    {H : ℕ → Type*} [∀ n, Group (H n)] [∀ n, TopologicalSpace (H n)]
    [∀ n, DiscreteTopology (H n)]
    (ρ : ∀ n, absoluteInertia K Ω →* H n)
    (hρ : ∀ n, Continuous (ρ n)) (hpow : ∀ n, IsPGroup ℓ (ρ n).range)
    (hker : ∀ n, (ρ (n + 1)).ker ≤ (ρ n).ker) :
    ∃ g : absoluteInertia K Ω, ∀ n, GeneratesInertiaRange K Ω (ρ n) g := by
  let I := absoluteInertia K Ω
  have : CompactSpace I := LocalGalois.SepClosed.compactSpace_absoluteInertia K Ω
  let S (n : ℕ) : Set I := (ρ n) ⁻¹' {r | ∀ x : I, ∃ k : ℤ, r ^ k = ρ n x}
  have hS (n : ℕ) (g : I) : g ∈ S n ↔ GeneratesInertiaRange K Ω (ρ n) g := by
    change g ∈ S n ↔ ∀ x : I, ∃ k : ℤ, ρ n (g ^ k) = ρ n x
    simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, map_zpow]
  have hd (n : ℕ) : S (n + 1) ⊆ S n := by
    intro g hg
    apply (hS n g).mpr
    intro x
    obtain ⟨k, hk⟩ := (hS (n + 1) g).mp hg x
    have hin : g ^ k * x⁻¹ ∈ (ρ (n + 1)).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hk, mul_inv_cancel]
    have he := MonoidHom.mem_ker.mp (hker n hin)
    rw [map_mul, map_inv, mul_inv_eq_one] at he
    exact ⟨k, he⟩
  have hn (n : ℕ) : (S n).Nonempty := by
    have := isCyclic_inertia_range_of_isPGroup K Ω hℓ (ρ n) (hρ n) (hpow n)
    obtain ⟨y, hy⟩ := IsCyclic.exists_generator (α := (ρ n).range)
    obtain ⟨g, hg⟩ := y.property
    refine ⟨g, (hS n g).mpr fun x => ?_⟩
    obtain ⟨k, hk⟩ := hy ((ρ n).rangeRestrict x)
    refine ⟨k, ?_⟩
    rw [map_zpow, hg]
    exact congrArg Subtype.val hk
  have hc (n : ℕ) : IsClosed (S n) := (isClosed_discrete _).preimage (hρ n)
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S hd hn (hc 0).isCompact hc
  exact ⟨g, fun n => (hS n g).mp (Set.mem_iInter.mp hg n)⟩

end Langlands.GaloisCohomology.Local
