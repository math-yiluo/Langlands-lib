import Langlands.Representation.Jacquet.LocalizationExactnessProof
import Langlands.Representation.Jacquet.CoinvariantSubrepresentationRelationsProof
import Langlands.Representation.Smooth.Transfer.PullbackProof
import Mathlib.Analysis.Complex.Basic

/-! # Positive values on a radical orbit detect a coinvariant class -/

noncomputable section

namespace Langlands.Jacquet

universe uG uV

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- A linear functional that is positive on `v` and nonnegative on its `U`-orbit
detects a nonzero coinvariant class when compact subsets of `U` lie in compact subgroups. -/
theorem mk_ne_zero_of_re_nonneg_on_orbit (ρ : Representation ℂ G V) (hρ : IsSmooth ρ)
    (U : Subgroup G) (hU : Localization.IsLimitOfCompactSubgroups U)
    (v : V) (ℓ : V →ₗ[ℂ] ℂ) (hpos : 0 < (ℓ v).re)
    (hnonneg : ∀ u : U, 0 ≤ (ℓ (ρ u v)).re) :
    mk ρ U v ≠ 0 := by
  classical
  intro hv
  have hrel : v ∈ Localization.relations ρ U 1 := by
    rw [Localization.relations_one]
    exact (Representation.Coinvariants.mk_eq_zero (ρ.comp U.subtype)).mp hv
  obtain ⟨K, hK, hvK⟩ := (Localization.mem_relations_iff_compact U hU 1 ρ v).mp hrel
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let τ : Representation ℂ K V := (ρ.comp U.subtype).comp K.subtype
  have hτ : IsSmooth τ := isSmooth_comp K.subtype continuous_subtype_val
    (isSmooth_comp U.subtype continuous_subtype_val hρ)
  have hvτ : v ∈ Representation.Coinvariants.ker τ := by
    simpa only [MonoidHom.one_comp, Localization.relations_one] using hvK
  let L : OpenSubgroup K := ⊤
  have hL : IsCompact (L : Set K) := isCompact_univ
  have hzero : Compact.averageMap τ hτ L hL v = 0 := by
    apply (Compact.averageMap_eq_zero_iff τ hτ L hL v).mpr
    change v ∈ relations τ ⊤
    rw [relations_top_eq_ker]
    exact hvτ
  let π : Representation ℂ L V := τ.comp L.toSubgroup.subtype
  let Ω := Compact.orbit π v
  have : Finite Ω := Compact.finite_orbit_of_smooth τ hτ L hL v
  let _ : Fintype Ω := Fintype.ofFinite Ω
  let z : Ω := ⟨v, ⟨1, by simp⟩⟩
  have hsum : 0 < ∑ x : Ω, (ℓ x.val).re := by
    refine Finset.sum_pos' (fun x _ => ?_) ⟨z, Finset.mem_univ _, hpos⟩
    obtain ⟨k, hk⟩ := x.property
    rw [← hk]
    exact hnonneg k.val.val
  have hs : (∑ x : Ω, ℓ x.val) ≠ 0 := by
    intro h
    have he := congrArg Complex.reAddGroupHom h
    rw [map_sum, map_zero] at he
    exact (ne_of_gt hsum) he
  have hc : (Fintype.card Ω : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  change Compact.orbitMean π v = 0 at hzero
  rw [Compact.orbitMean_eq_finiteMean, Compact.finiteMean] at hzero
  have he := congrArg ℓ hzero
  rw [map_smul, map_sum, map_zero, smul_eq_mul] at he
  exact (mul_ne_zero (inv_ne_zero hc) hs) he

end Langlands.Jacquet
