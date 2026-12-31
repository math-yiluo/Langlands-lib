import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Algebra.Group.Commute.Basic

/-! # Comparing contraction along powers in a topological group -/

open Filter Topology
namespace Langlands.Stabilization.Local.WeightedPadic

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Contraction by conjugating with negative powers of the indicated element. -/
def ContractsBy (x u : G) : Prop :=
  Tendsto (fun n : ℕ => x⁻¹ ^ n * u * x ^ n) atTop (𝓝 1)

namespace ContractsBy

variable {x u z : G}

private theorem uniform_conj {K U : Set G} (hK : IsCompact K) (hU : U ∈ 𝓝 (1 : G)) :
    ∃ V ∈ 𝓝 (1 : G), ∀ y ∈ V, ∀ g ∈ K, g⁻¹ * y * g ∈ U := by
  obtain ⟨W, hWU, hW, h1⟩ := mem_nhds_iff.mp hU
  have hc : Continuous (fun p : G × G => p.2⁻¹ * p.1 * p.2) :=
    (continuous_snd.inv.mul continuous_fst).mul continuous_snd
  obtain ⟨V, A, hV, _, hv, ha, hsub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (1 : G))) hK (hW.preimage hc) (by
      rintro ⟨y, g⟩ ⟨hy, _⟩
      change y = 1 at hy
      simpa only [Set.mem_preimage, hy, mul_one, inv_mul_cancel] using h1)
  exact ⟨V, hV.mem_nhds (hv rfl), fun y hy g hg => hWU (hsub (a := (y, g)) ⟨hy, ha hg⟩)⟩

theorem pow_iff (k : ℕ) (hk : 0 < k) : ContractsBy (x ^ k) u ↔ ContractsBy x u := by
  constructor
  · intro h U hU
    obtain ⟨V, hv, hu⟩ := uniform_conj
      ((Set.finite_Iio k).image fun n : ℕ => x ^ n).isCompact hU
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually hv)
    refine eventually_atTop.2 ⟨N * k, fun n hn => ?_⟩
    have ha := hN (n / k) ((Nat.le_div_iff_mul_le hk).2 hn)
    have he := hu _ ha _ ⟨n % k, Nat.mod_lt n hk, rfl⟩
    change x⁻¹ ^ n * u * x ^ n ∈ U
    rw [inv_pow, ← Nat.mod_add_div n k, Nat.add_comm, pow_add, pow_mul]
    simpa only [inv_pow, mul_inv_rev, mul_assoc] using he
  · intro h
    have ht : Tendsto (fun n : ℕ => k * n) atTop atTop := by
      exact tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hk) tendsto_id
    simpa only [ContractsBy, Function.comp_def, ← inv_pow, pow_mul] using
      (show Tendsto _ atTop (𝓝 (1 : G)) from h).comp ht

/-- Compact powers of a commuting factor preserve contraction. -/
theorem mul (h : ContractsBy x u) (hxz : Commute x z)
    {K : Set G} (hK : IsCompact K) (hz : ∀ n : ℕ, z ^ n ∈ K) : ContractsBy (x * z) u := by
  intro U hU
  obtain ⟨V, hv, hu⟩ := uniform_conj hK hU
  refine (h.eventually hv).mono ?_
  intro n hn
  have he := hu _ hn _ (hz n)
  change (x * z)⁻¹ ^ n * u * (x * z) ^ n ∈ U
  rw [inv_pow, hxz.mul_pow]
  simpa only [inv_pow, mul_inv_rev, mul_assoc] using he

/-- Within a commuting product, a factor in a compact subgroup does not
affect the contraction test. -/
theorem mul_iff (hxz : Commute x z) {K : Subgroup G} (hK : IsCompact (K : Set G))
    (hz : z ∈ K) : ContractsBy (x * z) u ↔ ContractsBy x u := by
  refine ⟨fun h => ?_, fun h => h.mul hxz hK (fun n => K.pow_mem hz n)⟩
  have h' := h.mul ((hxz.mul_left (Commute.refl z)).inv_right) hK
    (fun n => K.pow_mem (K.inv_mem hz) n)
  rwa [mul_inv_cancel_right] at h'

end ContractsBy
end Langlands.Stabilization.Local.WeightedPadic
