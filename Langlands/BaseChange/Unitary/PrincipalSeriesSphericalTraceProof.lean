import Langlands.BaseChange.Unitary.PrincipalSeriesSphericalTrace
import Langlands.BaseChange.Unitary.PrincipalSeriesLeviRestriction
import Langlands.Topology.LocallyProfiniteProof

/-! # Computing the twisted trace on the spherical line -/

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.PrincipalSeries.BorelData

open MeasureTheory HarmonicAnalysis

universe uG uV

/-- The twisted trace is computed on the fixed space, which embeds into the scalars by
principal series evaluation at the identity. -/
theorem sphericalTrace {G : Type uG} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (B : BorelData G) : SphericalTrace.{uG,uV} B := by
  intro hIw μ _ V _ _ ρ hρ A hA χ i hi f a hf ha
  have : NonarchimedeanGroup G :=
    { is_nonarchimedean := fun U hU => by
        obtain ⟨K, -, hKU⟩ := ((Topology.LocallyProfiniteProof.vanDantzig G).mp
          Topology.isLocallyProfinite_of_mathlib).2 U hU
        exact ⟨K, hKU⟩ }
  let E := fixedVectors ρ B.level.subgroup
  have : Module.Finite ℂ E := hρ.2 B.level.openSubgroup
  have hfix (v : E) : i v.val ∈ fixedVectors (B.principalSeries χ).representation B.level.subgroup := by
    intro k
    change (B.principalSeries χ).representation k (i v.val) = i v.val
    rw [← Representation.IntertwiningMap.isIntertwining, show ρ k v.val = v.val from v.property k]
  let L : E →ₗ[ℂ] ℂ :=
    { toFun := fun v => B.eval χ (i v.val) 1
      map_add' := fun x y => by rw [Submodule.coe_add, map_add]; rfl
      map_smul' := fun c x => by rw [Submodule.coe_smul_of_tower, map_smul]; rfl }
  have hL : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hne
    exact B.eval_one_ne_zero_of_mem_fixedVectors hIw (hfix v)
      (fun he => hne (Subtype.ext (hi (he.trans (map_zero i).symm)))) hv
  have hdim := LinearMap.finrank_le_finrank_of_injective hL
  rw [Module.finrank_self] at hdim
  let T := (Hecke.integratedAction μ ρ hρ.1 f).comp A
  have hr : T.range ≤ E := (LinearMap.range_comp_le_range _ _).trans
    (Hecke.integratedAction_range_le_fixedVectors μ ρ hρ.1 hf)
  have ht : FiniteRankEnd.onSubspace T E hr = a • (1 : Module.End ℂ E) := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change Hecke.integratedAction μ ρ hρ.1 f (A v.val) = a • v.val
    apply hi
    rw [hA _ v.property, Hecke.integratedAction_intertwiner μ hρ.1 (B.principalSeries χ).2 i,
      ha _ (hfix v), map_smul]
  rw [twistedDistribution_apply, FiniteRankEnd.trace_eq_subspace _ E hr]
  change LinearMap.trace ℂ E (FiniteRankEnd.onSubspace T E hr) = _
  rw [ht, map_smul, LinearMap.trace_one, smul_eq_mul]
  split
  · rename_i h
    have hpos : 0 < Module.finrank ℂ E := Module.finrank_pos
    rw [show Module.finrank ℂ E = 1 by omega, Nat.cast_one, mul_one]
  · rename_i h
    have : Subsingleton E := not_nontrivial_iff_subsingleton.mp h
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]

end Langlands.BaseChange.Unitary.PrincipalSeries.BorelData
