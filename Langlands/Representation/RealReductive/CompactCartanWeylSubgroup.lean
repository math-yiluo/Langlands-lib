import Langlands.Representation.RealReductive.CartanWeylSubgroup
import Langlands.Representation.RealReductive.RegularCompactConjugation

/-! # The compact Cartan in the linear realization of the maximal compact subgroup -/

noncomputable section

open Langlands.LinearLieGroup Set Topology

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {h : LieSubalgebra ℝ R.lieAlgebra}

/-- Realize the maximal compact subgroup inside the units of the ambient algebra. -/
def compactUnitsEquiv : R.maximalCompact ≃ₜ* R.compactToUnits.range :=
  rangeHomeomorph R.isClosedEmbedding_compactToUnits

/-- Include a compact Cartan subgroup in the maximal compact subgroup. -/
def cartanSubgroupToMaximalCompact (hh : R.IsCompactCartan h) :
    R.cartanSubgroup h →* R.maximalCompact where
  toFun t := ⟨t, R.cartanSubgroup_mem_maximalCompact_of_isCompactCartan hh t⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem continuous_cartanSubgroupToMaximalCompact (hh : R.IsCompactCartan h) :
    Continuous (R.cartanSubgroupToMaximalCompact hh) :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- Realize a compact Cartan subgroup inside the linear maximal compact subgroup. -/
def cartanToCompactUnits (hh : R.IsCompactCartan h) :
    R.cartanSubgroup h →* R.compactToUnits.range :=
  (R.zeroGroupToUnits.comp (R.cartanSubgroup h).subtype).codRestrict _ fun t =>
    ⟨R.cartanSubgroupToMaximalCompact hh t, rfl⟩

theorem isEmbedding_cartanToCompactUnits (hh : R.IsCompactCartan h) :
    IsEmbedding (R.cartanToCompactUnits hh) := by
  have he := (R.isClosedEmbedding_zeroGroupToUnits.comp
    (R.isClosed_cartanSubgroup h).isClosedEmbedding_subtypeVal).isEmbedding
  exact he.codRestrict (R.compactToUnits.range : Set Aˣ)
    (fun t => (R.cartanToCompactUnits hh t).property)

/-- The Cartan subgroup, in the linear realization of the maximal compact subgroup. -/
def compactCartanRange (hh : R.IsCompactCartan h) : Subgroup R.compactToUnits.range :=
  (R.cartanToCompactUnits hh).range

/-- Identify a compact Cartan subgroup with its range inside the linear compact subgroup. -/
def compactCartanRangeEquiv (hh : R.IsCompactCartan h) :
    R.cartanSubgroup h ≃ₜ* R.compactCartanRange hh := by
  let f := R.cartanToCompactUnits hh
  have hf := R.isEmbedding_cartanToCompactUnits hh
  let e := MulEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ he => hf.injective (congrArg (Subtype.val : f.range → R.compactToUnits.range) he),
      f.rangeRestrict_surjective⟩
  refine ⟨e, hf.continuous.subtype_mk _, ?_⟩
  change Continuous e.symm
  rw [hf.continuous_iff]
  exact continuous_subtype_val.congr fun u =>
    (congrArg (Subtype.val : f.range → R.compactToUnits.range) (e.apply_symm_apply u)).symm

/-- Inclusion of the linear compact subgroup in the linear zero group. -/
def compactUnitsInclusion : R.compactToUnits.range →* R.zeroGroupToUnits.range :=
  Subgroup.inclusion (by
    rintro u ⟨k, rfl⟩
    exact ⟨⟨k, R.maximalCompact_le_zeroGroup k.property⟩, rfl⟩)

theorem compactUnitsInclusion_mem_cartanRange_iff (hh : R.IsCompactCartan h)
    (u : R.compactToUnits.range) :
    R.compactUnitsInclusion u ∈ R.cartanRangeSubgroup h ↔ u ∈ R.compactCartanRange hh := by
  change (∃ t : R.cartanSubgroup h, R.zeroGroupToUnits t = (u : Aˣ)) ↔
    ∃ t : R.cartanSubgroup h, R.cartanToCompactUnits hh t = u
  exact exists_congr fun t =>
    ⟨fun he => Subtype.ext (show (R.cartanToCompactUnits hh t : Aˣ) = (u : Aˣ) from he),
      fun he => congrArg (Subtype.val : R.compactToUnits.range → Aˣ) he⟩

/-- The linear compact Cartan is closed in the linear compact subgroup. -/
theorem isClosed_compactCartanRange (hh : R.IsCompactCartan h) :
    IsClosed (R.compactCartanRange hh : Set R.compactToUnits.range) := by
  have he : (R.compactCartanRange hh : Set R.compactToUnits.range) =
      Subtype.val ⁻¹' (R.cartanUnitsSubgroup h : Set Aˣ) :=
    Set.ext fun u => (R.compactUnitsInclusion_mem_cartanRange_iff hh u).symm
  rw [he]
  exact (R.isClosed_cartanUnitsSubgroup h).preimage continuous_subtype_val

/-- The exponential Lie structure on the linear maximal compact subgroup. -/
theorem isExpLieAlgebra_compactUnits :
    IsExpLieAlgebra R.compactToUnits.range R.compactLieAlgebra :=
  isExpLieAlgebra_of_isClosed _ R.isClosed_compactToUnits_range

/-- The compact Lie algebra lies in the Lie algebra of the zero group. -/
theorem compactLieAlgebra_le_zeroGroupLieAlgebra :
    R.compactLieAlgebra ≤ R.zeroGroupLieAlgebra := by
  intro X hX
  change ∀ t : ℝ, expUnit A (t • X) ∈ R.compactToUnits.range at hX
  change ∀ t : ℝ, expUnit A (t • X) ∈ R.zeroGroupToUnits.range
  intro r
  exact (R.compactUnitsInclusion ⟨_, hX r⟩).property

/-- Include the compact Lie algebra in the Lie algebra of the zero group. -/
def compactLieInclusion : R.compactLieAlgebra →ₗ[ℝ] R.zeroGroupLieAlgebra :=
  Submodule.inclusion R.compactLieAlgebra_le_zeroGroupLieAlgebra

/-- The Cartan Lie algebra as a subspace of the compact Lie algebra. -/
def cartanLieSubmoduleInCompact (h : LieSubalgebra ℝ R.lieAlgebra) : Submodule ℝ R.compactLieAlgebra :=
  (R.cartanLieSubmoduleInZeroGroup h).comap R.compactLieInclusion

/-- Every direction in a compact Cartan of the zero Lie algebra is a compact direction. -/
theorem mem_compactLieAlgebra_of_mem_cartanLieSubmoduleInZeroGroup
    (hh : R.IsCompactCartan h) {Y : R.zeroGroupLieAlgebra}
    (hY : Y ∈ R.cartanLieSubmoduleInZeroGroup h) : (Y : A) ∈ R.compactLieAlgebra := by
  rw [R.compactLieAlgebra_eq_map_realKAlgebra]
  exact ⟨R.zeroLieAlgebraInclusion Y, hh.2 hY, rfl⟩

/-- The linear compact Cartan is an abelian exponential Lie subgroup of the compact group. -/
theorem isAbelianLieSubgroup_compactCartanRange (hR : R.IsConnectedRealPoints)
    (hh : R.IsCompactCartan h) :
    R.isExpLieAlgebra_compactUnits.IsAbelianLieSubgroup (R.compactCartanRange hh)
      (R.cartanLieSubmoduleInCompact h) := by
  let k := R.isExpLieAlgebra_compactUnits
  let i := R.compactUnitsInclusion
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  let hA := R.isAbelianLieSubgroup_cartanRange hR hh.1
  let hmem := R.compactUnitsInclusion_mem_cartanRange_iff hh
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Y hY
    exact (hmem (k.expG Y)).mp (hA.expG_mem (R.compactLieInclusion Y) hY)
  · intro ε hε
    obtain ⟨N, hN, hex⟩ := hA.exists_nhds ε hε
    refine ⟨i ⁻¹' N, hi.continuousAt.preimage_mem_nhds (by simpa only [map_one] using hN), ?_⟩
    intro a ha haN
    obtain ⟨Y, hY, hYε, hYa⟩ := hex (i a) ((hmem a).mpr ha) haN
    let X : R.compactLieAlgebra :=
      ⟨Y, R.mem_compactLieAlgebra_of_mem_cartanLieSubmoduleInZeroGroup hh hY⟩
    exact ⟨X, hY, hYε, Subtype.ext (congrArg (Subtype.val : R.zeroGroupToUnits.range → Aˣ) hYa)⟩
  · intro a ha b hb
    exact Subtype.ext (congrArg (Subtype.val : R.zeroGroupToUnits.range → Aˣ)
      (hA.mul_comm (i a) ((hmem a).mpr ha) (i b) ((hmem b).mpr hb)))
  · intro X hX Y hY
    exact hA.commute (R.compactLieInclusion X) hX (R.compactLieInclusion Y) hY
  · intro a ha Y hY
    exact Subtype.ext (congrArg (Subtype.val : R.zeroGroupLieAlgebra → A)
      (hA.adjoint_eq (i a) ((hmem a).mpr ha) (R.compactLieInclusion Y) hY))

end Langlands.RealReductive.RealReductiveGroup
