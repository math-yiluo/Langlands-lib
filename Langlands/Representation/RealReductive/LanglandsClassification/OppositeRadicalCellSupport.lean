import Langlands.Representation.Archimedean.CoverOppositeChamberComparison
import Langlands.Representation.RealReductive.LanglandsClassification.OppositeRadicalCell

/-! # A compression determinant detecting the opposite cell -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Filter Function Langlands.LinearLieGroup Set _root_.Topology

open private commute_regularUnit_of_compact_mem_convergent
  from Langlands.Representation.Archimedean.CoverOppositeWeightSupport

open private opposite_conj_mem
  from Langlands.Representation.RealReductive.LanglandsClassification.OppositeRayConjugation

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

local notation "N" => P.coverNbar (MonoidHom.id G)
local notation "S" => P.inducingSubgroup
local notation "K" => R.maximalCompact
local notation "q" => P.regularUnit
local notation "B" => convergentConjugationSubalgebra q

private theorem mem_range_oppositeCellMap_of_levi_mul {z g : G} (hz : z ∈ P.leviSubgroup)
    (hg : (QuotientGroup.mk (z * g) : G ⧸ S) ∈ range P.oppositeCellMap) :
    (QuotientGroup.mk g : G ⧸ S) ∈ range P.oppositeCellMap := by
  obtain ⟨n, hn⟩ := hg
  let m : N := ⟨z⁻¹ * (n : G) * z, by
    simpa only [inv_inv] using opposite_conj_mem P (P.leviSubgroup.inv_mem hz) n⟩
  refine ⟨m, QuotientGroup.eq.mpr ?_⟩
  have hs : (n : G)⁻¹ * (z * g) ∈ S := QuotientGroup.eq.mp hn
  change (z⁻¹ * (n : G) * z)⁻¹ * g ∈ S
  rw [show (z⁻¹ * (n : G) * z)⁻¹ * g = z⁻¹ * ((n : G)⁻¹ * (z * g)) by group]
  exact (S).mul_mem (P.leviSubgroup_le_inducingSubgroup (P.leviSubgroup.inv_mem hz)) hs

private theorem exists_oppositeCell_compact_cluster {g : G}
    (hg : (P.oppositeCompression (↑(R.toUnits g)⁻¹ : 𝔸)).det ≠ 0) :
    ∃ l : K,
      MapClusterPt l atTop (fun j : ℕ =>
        P.compactPart ((P.splitPartExp P.regularElement : G) ^ j * g)) ∧
      (R.toUnits (l : G) : 𝔸) ∈ B := by
  let a : G := P.splitPartExp P.regularElement
  have ha : R.toUnits a = q := R.toUnits_exp P.regularLie
  obtain ⟨n, b, hgb, hn, hb⟩ :=
    P.exists_convergent_factor_of_det_oppositeCompression_inv_ne_zero (R.toUnits g) hg
  let v (j : ℕ) := q ^ j * n * (q ^ j)⁻¹
  have hv : Tendsto v atTop (𝓝 1) := by
    apply Units.isOpenEmbedding_val.isEmbedding.tendsto_nhds_iff.mpr
    have ht := (mem_contractionSpace.mp hn).add_const (1 : 𝔸)
    have he (j : ℕ) : (v j : 𝔸) = unitConjugation ((q⁻¹) ^ j)⁻¹ ((n : 𝔸) - 1) + 1 := by
      rw [map_sub, unitConjugation_one, sub_add_cancel, inv_pow, inv_inv]
      rfl
    simpa only [Function.comp_def, Units.val_one, he, zero_add] using ht
  let c (j : ℕ) := P.compactPart (a ^ j * g)
  have hcB (j : ℕ) : (↑((v j)⁻¹ * R.toUnits (c j : G)) : 𝔸) ∈ B := by
    let s := P.inducingPart (a ^ j * g)
    let d := R.toUnits (s : G)
    have hdu : R.toUnits (a ^ j * g) = R.toUnits (c j : G) * d :=
      ((congrArg R.toUnits (P.compactPart_mul_inducingPart (a ^ j * g))).symm.trans
        (map_mul R.toUnits _ _))
    have hdB : (d : 𝔸) ∈ B := P.coe_mem_convergentConjugationSubalgebra_of_parabolic s.property
    have hvj : v j * (q ^ j * b) = R.toUnits (a ^ j * g) := by
      simp only [v, map_mul, map_pow, ha, hgb, mul_assoc, inv_mul_cancel_left]
    have he : (v j)⁻¹ * R.toUnits (c j : G) = q ^ j * b * d⁻¹ := by
      rw [← mul_inv_cancel_right (R.toUnits (c j : G)) d, ← mul_assoc, ← hdu, ← hvj,
        inv_mul_cancel_left]
    rw [he, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val]
    exact (B).mul_mem ((B).mul_mem ((B).pow_mem
      (mem_convergentConjugationSubalgebra_of_commute (Commute.refl (q : 𝔸))) j) hb)
      (unit_inv_mem_convergentConjugationSubalgebra hdB)
  let : CompactSpace K := isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
  obtain ⟨l, _, hl⟩ := isCompact_univ.exists_mapClusterPt
    (f := atTop) (u := c) (by simp)
  let L : Filter ℕ := atTop ⊓ comap c (𝓝 l)
  have : NeBot L := neBot_inf_comap_iff_map.mpr (by rw [inf_comm]; exact hl)
  have hc : Tendsto c L (𝓝 l) := tendsto_comap.mono_left inf_le_right
  have hu : Continuous (fun x : K => R.toUnits (x : G)) :=
    R.isEmbedding.continuous.comp continuous_subtype_val
  have ht := (hv.mono_left (show L ≤ atTop from inf_le_left)).inv.mul ((hu.tendsto l).comp hc)
  have hlim : Tendsto (fun j => (↑((v j)⁻¹ * R.toUnits (c j : G)) : 𝔸)) L
      (𝓝 (R.toUnits (l : G) : 𝔸)) := by
    simpa only [Function.comp_def, inv_one, one_mul] using
      (Units.continuous_val.tendsto _).comp ht
  exact ⟨l, hl, (B).toSubmodule.closed_of_finiteDimensional.mem_of_tendsto
    hlim (Eventually.of_forall hcB)⟩

/-- A nonzero opposite compression places the coset in the opposite cell. -/
theorem mem_range_oppositeCellMap_of_det_ne_zero (hr : P.IsAmbientRegular) {g : G}
    (hg : (P.oppositeCompression (↑(R.toUnits g)⁻¹ : 𝔸)).det ≠ 0) :
    (QuotientGroup.mk g : G ⧸ S) ∈ range P.oppositeCellMap := by
  obtain ⟨l, hl, hB⟩ := P.exists_oppositeCell_compact_cluster hg
  have hcomm := commute_regularUnit_of_compact_mem_convergent P l hB
  have hlS : (l : G) ∈ S := P.leviSubgroup_le_inducingSubgroup
    (P.toUnits_mem_leviUnits_iff.mp
      ⟨⟨l, rfl⟩, fun H hH => (hr _ hcomm H hH).symm⟩)
  have hlq : (QuotientGroup.mk (1 : G) : G ⧸ S) = QuotientGroup.mk (l : G) :=
    QuotientGroup.eq.mpr (by simpa only [inv_one, one_mul] using hlS)
  have hlU : (QuotientGroup.mk (l : G) : G ⧸ S) ∈ range P.oppositeCellMap :=
    ⟨1, hlq⟩
  have hU : IsOpen (range P.oppositeCellMap) := P.isOpenEmbedding_oppositeCellMap.isOpen_range
  let mk (k : K) : G ⧸ S := QuotientGroup.mk (k : G)
  have hmk : Continuous mk := QuotientGroup.continuous_mk.comp continuous_subtype_val
  obtain ⟨j, hj⟩ := (hl.frequently ((hU.preimage hmk).mem_nhds hlU)).exists
  let a : G := P.splitPartExp P.regularElement
  have haz : a ^ j ∈ P.leviSubgroup := P.leviSubgroup.pow_mem
    (P.splitPartExp P.regularElement).property j
  apply P.mem_range_oppositeCellMap_of_levi_mul haz
  have hj' : mk (P.compactPart (a ^ j * g)) ∈ range P.oppositeCellMap := hj
  have hq : mk (P.compactPart (a ^ j * g)) = QuotientGroup.mk (a ^ j * g) := by
    apply QuotientGroup.eq.mpr
    nth_rw 2 [← P.compactPart_mul_inducingPart (a ^ j * g)]
    rw [inv_mul_cancel_left]
    exact (P.inducingPart (a ^ j * g)).property
  exact hq ▸ hj'

end Langlands.RealReductive.ParabolicPair
