import Langlands.Representation.RealReductive.CompactCartanDiscriminant
import Langlands.Representation.RealReductive.EllipticCartanPhase

/-! # The elliptic Cartan subgroup inside the maximal compact subgroup -/

noncomputable section

open Langlands.LinearLieGroup Set Topology

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {h : LieSubalgebra ℝ R.lieAlgebra}

/-- Include an elliptic Cartan subgroup in the maximal compact subgroup. -/
def ellipticToK (hR : R.IsConnectedRealPoints) (hh : R.IsEllipticCartan h) :
    R.cartanSubgroup h →* R.maximalCompact where
  toFun t := ⟨t, by
    have ht : (t : R.zeroGroup) ∈ R.cartanCompactPart h := by
      rw [← cartanSubgroup_eq_cartanCompactPart_of_isEllipticCartan (connectedRealPointsInnerType A G R hR) hh]
      exact t.property
    exact ht.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem continuous_ellipticToK (hR : R.IsConnectedRealPoints) (hh : R.IsEllipticCartan h) :
    Continuous (R.ellipticToK hR hh) :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- Realize an elliptic Cartan subgroup inside the linear maximal compact subgroup. -/
def ellipticToUnits (hR : R.IsConnectedRealPoints) (hh : R.IsEllipticCartan h) :
    R.cartanSubgroup h →* R.compactToUnits.range :=
  (R.zeroGroupToUnits.comp (R.cartanSubgroup h).subtype).codRestrict _ fun t =>
    ⟨R.ellipticToK hR hh t, rfl⟩

theorem isEmbedding_ellipticToUnits (hR : R.IsConnectedRealPoints) (hh : R.IsEllipticCartan h) :
    IsEmbedding (R.ellipticToUnits hR hh) := by
  have he := (R.isClosedEmbedding_zeroGroupToUnits.comp
    (R.isClosed_cartanSubgroup h).isClosedEmbedding_subtypeVal).isEmbedding
  exact he.codRestrict (R.compactToUnits.range : Set Aˣ)
    (fun t => (R.ellipticToUnits hR hh t).property)

/-- The Cartan subgroup, in the linear realization of the maximal compact subgroup. -/
def ellipticRange (hR : R.IsConnectedRealPoints) (hh : R.IsEllipticCartan h) : Subgroup R.compactToUnits.range :=
  (R.ellipticToUnits hR hh).range

/-- Identify an elliptic Cartan subgroup with its range inside the linear compact subgroup. -/
def ellipticRangeEquiv (hR : R.IsConnectedRealPoints) (hh : R.IsEllipticCartan h) :
    R.cartanSubgroup h ≃ₜ* R.ellipticRange hR hh := by
  let f := R.ellipticToUnits hR hh
  have hf := R.isEmbedding_ellipticToUnits hR hh
  let e := MulEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ he => hf.injective (congrArg (Subtype.val : f.range → R.compactToUnits.range) he),
      f.rangeRestrict_surjective⟩
  refine ⟨e, hf.continuous.subtype_mk _, ?_⟩
  change Continuous e.symm
  rw [hf.continuous_iff]
  exact continuous_subtype_val.congr fun u =>
    (congrArg (Subtype.val : f.range → R.compactToUnits.range) (e.apply_symm_apply u)).symm

theorem compactUnitsInclusion_mem_elliptic_iff (hR : R.IsConnectedRealPoints) (hh : R.IsEllipticCartan h)
    (u : R.compactToUnits.range) :
    R.compactUnitsInclusion u ∈ R.cartanRangeSubgroup h ↔ u ∈ R.ellipticRange hR hh := by
  change (∃ t : R.cartanSubgroup h, R.zeroGroupToUnits t = (u : Aˣ)) ↔
    ∃ t : R.cartanSubgroup h, R.ellipticToUnits hR hh t = u
  exact exists_congr fun t =>
    ⟨fun he => Subtype.ext (show (R.ellipticToUnits hR hh t : Aˣ) = (u : Aˣ) from he),
      fun he => congrArg (Subtype.val : R.compactToUnits.range → Aˣ) he⟩

/-- The linear elliptic Cartan is closed in the linear compact subgroup. -/
theorem isClosed_ellipticRange (hR : R.IsConnectedRealPoints) (hh : R.IsEllipticCartan h) :
    IsClosed (R.ellipticRange hR hh : Set R.compactToUnits.range) := by
  have he : (R.ellipticRange hR hh : Set R.compactToUnits.range) =
      Subtype.val ⁻¹' (R.cartanUnitsSubgroup h : Set Aˣ) :=
    Set.ext fun u => (R.compactUnitsInclusion_mem_elliptic_iff hR hh u).symm
  rw [he]
  exact (R.isClosed_cartanUnitsSubgroup h).preimage continuous_subtype_val

/-- Every direction in an elliptic Cartan of the zero Lie algebra is a compact direction. -/
theorem elliptic_mem_compactLieAlgebra
    (hR : R.IsConnectedRealPoints) (hh : R.IsEllipticCartan h) {Y : R.zeroGroupLieAlgebra}
    (hY : Y ∈ R.cartanLieSubmoduleInZeroGroup h) : (Y : A) ∈ R.compactLieAlgebra := by
  rw [R.compactLieAlgebra_eq_map_realKAlgebra]
  exact ⟨R.zeroLieAlgebraInclusion Y, R.mem_realKAlgebra_of_mem_lieZeroGroup (connectedRealPointsInnerType A G R hR) hh hY
    (R.zeroLieAlgebraInclusion_mem_lieZeroGroup Y), rfl⟩

/-- The linear elliptic Cartan is an abelian exponential Lie subgroup of the compact group. -/
theorem isAbelianLieSubgroup_ellipticRange
    (hR : R.IsConnectedRealPoints) (hh : R.IsEllipticCartan h) :
    R.isExpLieAlgebra_compactUnits.IsAbelianLieSubgroup (R.ellipticRange hR hh)
      (R.cartanLieSubmoduleInCompact h) := by
  let k := R.isExpLieAlgebra_compactUnits
  let i := R.compactUnitsInclusion
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  let hA := R.isAbelianLieSubgroup_cartanRange hR hh.1.1
  let hmem := R.compactUnitsInclusion_mem_elliptic_iff hR hh
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Y hY
    exact (hmem (k.expG Y)).mp (hA.expG_mem (R.compactLieInclusion Y) hY)
  · intro ε hε
    obtain ⟨N, hN, hex⟩ := hA.exists_nhds ε hε
    refine ⟨i ⁻¹' N, hi.continuousAt.preimage_mem_nhds (by simpa only [map_one] using hN), ?_⟩
    intro a ha haN
    obtain ⟨Y, hY, hYε, hYa⟩ := hex (i a) ((hmem a).mpr ha) haN
    let X : R.compactLieAlgebra :=
      ⟨Y, R.elliptic_mem_compactLieAlgebra hR hh hY⟩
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
