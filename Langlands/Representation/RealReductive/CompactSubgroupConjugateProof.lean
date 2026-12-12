import Langlands.Group.OpenSubgroupPositivePowers
import Langlands.Group.PolynomialStarCompactConjugacy
import Langlands.Representation.RealReductive.CompactSubgroupConjugateStatement
import Langlands.Representation.RealReductive.PolarFactors

/-! # Compact subgroups are conjugate into the Cartan fixed subgroup -/

noncomputable section

namespace Langlands.RealReductive

open Matrix Topology
open Langlands.Group.AlgebraicPolar Langlands.Group.InternalPolarFactors
open Langlands.Group.MatrixPolarCompact Langlands.Group.PolynomialStarCompactConjugacy

set_option autoImplicit false

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- É. Cartan's compact-subgroup conjugacy theorem for a linear real reductive group. -/
theorem compactSubgroupConjugate (R : RealReductiveGroup 𝔸 G) :
    CompactSubgroupConjugateStatement R := by
  intro H hH
  let ρ := R.matrixRealization
  let L := H.map ρ
  have hL : IsCompact (L : Set (GL (Fin (Module.finrank ℝ 𝔸)) ℝ)) :=
    hH.image R.isClosedEmbedding_matrixRealization.continuous
  have hHull : IsClosed (R.regularHull : Set (GL (Fin (Module.finrank ℝ 𝔸)) ℝ)) :=
    R.isClosedEmbedding_regularUnits.isClosedMap _ R.isClosed_hull
  have hle : L ≤ R.regularHull := by
    rintro _ ⟨h, _, rfl⟩
    exact R.matrixRealization_range_le ⟨h, rfl⟩
  obtain ⟨g, hg, hconj⟩ := exists_conj_unitary R.regularHull L hHull
    R.isPolynomiallyDefined_regularHull (fun _ => R.star_mem_regularHull) hL hle
  obtain ⟨a, k, ha, _, haPos, hk, rfl⟩ := exists_posDef_unitary_factors R.regularHull
    R.isPolynomiallyDefined_regularHull (fun _ => R.star_mem_regularHull) g hg
  let S := ρ.range.subgroupOf R.regularHull
  have hS : IsOpen (S : Set R.regularHull) := by
    obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.mp R.isOpen_range
    obtain ⟨V, hV, hVeq⟩ := R.isClosedEmbedding_regularUnits.isInducing.isOpen_iff.mp hU
    refine isOpen_induced_iff.mpr ⟨V, hV, ?_⟩
    ext ⟨M, hM⟩
    obtain ⟨b, hb, rfl⟩ := hM
    change R.regularUnits b ∈ V ↔ R.regularUnits b ∈ ρ.range
    rw [← Set.mem_preimage, hVeq]
    have hb' : (⟨b, hb⟩ : R.hull) ∈ Subtype.val ⁻¹' U ↔ b ∈ R.toUnits.range := by
      rw [hUeq]
      rfl
    rw [show b ∈ U ↔ b ∈ R.toUnits.range from hb']
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, R.isClosedEmbedding_regularUnits.injective hx⟩
  have haS := positivePower_mem_openSubgroup R.regularHull
    R.isPolynomiallyDefined_regularHull S hS ⟨a, ha⟩ haPos 1
  have haRange : a ∈ ρ.range := by
    change positivePower a haPos 1 ∈ ρ.range at haS
    simpa only [positivePower_one] using haS
  obtain ⟨x, rfl⟩ := haRange
  refine ⟨x, fun h hh => ?_⟩
  rw [← R.unitarySubgroup_matrixRealization, mem_unitarySubgroup]
  let U := (Unitary.toUnits (R := Matrix (Fin (Module.finrank ℝ 𝔸))
    (Fin (Module.finrank ℝ 𝔸)) ℝ)).range
  have hkU : k ∈ U := ⟨⟨k.val, hk⟩, Units.ext rfl⟩
  have hhU : ((ρ x * k)⁻¹ * ρ h * (ρ x * k)) ∈ U :=
    ⟨⟨_, hconj (ρ h) ⟨h, hh, rfl⟩⟩, Units.ext rfl⟩
  have hmem := U.mul_mem (U.mul_mem hkU hhU) (U.inv_mem hkU)
  have heq : k * ((ρ x * k)⁻¹ * ρ h * (ρ x * k)) * k⁻¹ = ρ (x⁻¹ * h * x) := by
    simp only [map_mul, map_inv]
    group
  rw [heq] at hmem
  obtain ⟨z, hz⟩ := hmem
  rw [← hz]
  exact z.property

end Langlands.RealReductive
