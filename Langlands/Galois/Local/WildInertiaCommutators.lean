import Langlands.Galois.Local.TameFrobenius
import Langlands.LocalFactor.Ramification.Herbrand.LocalAbsoluteImageProof

/-!
# Wild inertia: commutators, `p`-power convergence and positive upper groups

For a nonarchimedean local field `K` with separable closure `Ω`, the closed wild inertia
subgroup `localWildInertia K Ω` contains every commutator of absolute inertia, its elements
have `p`-power powers converging to `1` in the Krull topology (`p` the residue
characteristic), and it contains the absolute upper ramification groups of positive index.
-/

noncomputable section

namespace Langlands.Ramification.Local

open ValuativeRel IsLocalRing Topology

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (Ω : Type*) [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

/-- Every commutator of two elements of absolute inertia lies in wild inertia: at every finite
Galois level the tame character `G₀ → 𝓀[L]ˣ` has commutative target and kernel `G₁`. -/
theorem commutator_mem_localWildInertia {x y : Ω ≃ₐ[K] Ω}
    (hx : x ∈ LocalGalois.SepClosed.absoluteInertia K Ω)
    (hy : y ∈ LocalGalois.SepClosed.absoluteInertia K Ω) :
    x * y * x⁻¹ * y⁻¹ ∈ localWildInertia K Ω := by
  rw [absoluteUpperWildInertia K Ω, Subgroup.mem_iInf]
  intro L
  rw [Subgroup.mem_comap]
  let T := localTopologicalData K L
  let _ : TopologicalSpace L := T.topology
  let _ : ValuativeRel L := T.valuativeRel
  have _ : IsNonarchimedeanLocalField L := T.localField
  have _ : ValuativeExtension K L := T.valuativeExtension
  let r := (absoluteFiniteRestriction K Ω L).toMonoidHom
  have h0 : ∀ z ∈ LocalGalois.SepClosed.absoluteInertia K Ω,
      r z ∈ GaloisCohomology.Local.lowerRamificationGroup K L 0 := by
    intro z hz
    have := (SepClosed.absoluteInertiaRestriction K Ω L ⟨z, hz⟩).2
    exact (lowerRamificationGroup_zero (SepClosed.finiteTopologicalData K Ω L) K).ge this
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  let θ := GaloisCohomology.Local.inertiaToResidueUnits (K := K) hϖ
  let a : GaloisCohomology.Local.lowerRamificationGroup K L 0 := ⟨r x, h0 x hx⟩
  let b : GaloisCohomology.Local.lowerRamificationGroup K L 0 := ⟨r y, h0 y hy⟩
  have hk : a * b * a⁻¹ * b⁻¹ ∈ θ.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (θ a) (θ b),
      mul_assoc, mul_assoc, mul_inv_cancel_left, mul_inv_cancel]
  rw [GaloisCohomology.Local.ker_inertiaToResidueUnits, Subgroup.mem_subgroupOf] at hk
  have he : r (x * y * x⁻¹ * y⁻¹) = ((a * b * a⁻¹ * b⁻¹ : _) : L ≃ₐ[K] L) := by
    simp [a, b, map_mul, map_inv]
  rw [he]
  exact hk

/-- Every element of wild inertia has `p`-power powers in every neighbourhood of `1`, where `p`
is the residue characteristic: at every finite Galois level its image lies in the first lower
ramification group, which is a `p`-group. -/
theorem exists_pow_mem_of_mem_localWildInertia {x : Ω ≃ₐ[K] Ω}
    (hx : x ∈ localWildInertia K Ω) {U : Set (Ω ≃ₐ[K] Ω)} (hU : U ∈ 𝓝 (1 : Ω ≃ₐ[K] Ω)) :
    ∃ a : ℕ, x ^ ringChar 𝓀[K] ^ a ∈ U := by
  obtain ⟨M, hM⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois U).mp hU
  rw [absoluteUpperWildInertia K Ω, Subgroup.mem_iInf] at hx
  have hxM := Subgroup.mem_comap.mp (hx M)
  let T := localTopologicalData K M
  let _ : TopologicalSpace M := T.topology
  let _ : ValuativeRel M := T.valuativeRel
  have _ : IsNonarchimedeanLocalField M := T.localField
  have _ : ValuativeExtension K M := T.valuativeExtension
  obtain ⟨a, ha⟩ := GaloisCohomology.Local.isPGroup_lowerRamificationGroup_one K M ⟨_, hxM⟩
  have hk : x ^ ringChar 𝓀[K] ^ a ∈ (AlgEquiv.restrictNormalHom M.toIntermediateField).ker := by
    rw [MonoidHom.mem_ker, map_pow]
    exact congrArg Subtype.val ha
  rw [IntermediateField.restrictNormalHom_ker] at hk
  exact ⟨a, hM hk⟩

end Langlands.Ramification.Local
