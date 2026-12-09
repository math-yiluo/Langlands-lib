import Langlands.Representation.RealReductive.SphericalFunctionProduct
import Langlands.Representation.Archimedean.ContinuousCoinducedCompactPicture

/-! # The real Iwasawa subgroup and its compact complement -/

noncomputable section

open Set Topology
open Langlands.LinearLieGroup

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup.IwasawaCoordinates

universe u v

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (d : R.IwasawaCoordinates)

local notation "𝔫" => R.iwasawaNilpotentSpace (d.direction : R.lieAlgebra)
local notation "S" => R.iwasawaAN d.isMaximalAbelian d.direction
local notation "K" => R.maximalCompact

/-- The `AN` factor of the Iwasawa decomposition, as a subgroup of `G`. -/
def iwasawaANSubgroup : Subgroup G := (S).comap R.toUnits

theorem isClosed_iwasawaANSubgroup : IsClosed (d.iwasawaANSubgroup : Set G) :=
  (R.isClosed_iwasawaAN d.isMaximalAbelian d.direction).preimage R.isEmbedding.continuous

theorem exists_exp_factors_iwasawaANSubgroup (p : d.iwasawaANSubgroup) :
    ∃ (X : d.split) (Y : 𝔫),
      (p : G) = R.exp (X : R.lieAlgebra) * R.exp (Y : R.lieAlgebra) := by
  have hp : R.toUnits p.val ∈ (S : Set 𝔸ˣ) := p.property
  rw [R.coe_iwasawaAN] at hp
  obtain ⟨_, ⟨X, rfl⟩, n, hn, hpn⟩ := hp
  obtain ⟨_, ⟨Y, hY, rfl⟩, rfl⟩ :=
    (R.bijOn_expUnit_iwasawaN d.isMaximalAbelian d.direction).surjOn hn
  refine ⟨X, ⟨Y, hY⟩, R.isEmbedding.injective ?_⟩
  rw [map_mul, R.toUnits_exp, R.toUnits_exp]
  exact hpn.symm

theorem exp_split_mul_exp_nilpotent_mem_iwasawaANSubgroup (X : d.split) (Y : 𝔫) :
    R.exp (X : R.lieAlgebra) * R.exp (Y : R.lieAlgebra) ∈ d.iwasawaANSubgroup := by
  change R.toUnits _ ∈ S
  rw [map_mul, R.toUnits_exp, R.toUnits_exp]
  have hA : R.iwasawaA d.isMaximalAbelian ≤ S := le_sup_left
  have hN : R.iwasawaN d.direction ≤ S := le_sup_right
  exact (S).mul_mem
    (hA (R.expUnit_mem_iwasawaA d.isMaximalAbelian X))
    (hN (R.expUnit_mem_iwasawaN d.isMaximalAbelian d.direction Y))

theorem disjoint_iwasawaANSubgroup_maximalCompact :
    Disjoint d.iwasawaANSubgroup K := by
  rw [Subgroup.disjoint_def]
  intro y hy hk
  apply R.isEmbedding.injective
  rw [map_one]
  exact Subgroup.disjoint_def.mp (R.disjoint_iwasawaAN_compact d.isMaximalAbelian d.direction)
    hy ⟨⟨y, hk⟩, rfl⟩

/-- Multiplication identifies `AN × K` homeomorphically with the group. -/
def iwasawaANCompactHomeomorph : d.iwasawaANSubgroup × K ≃ₜ G := by
  let f : d.iwasawaANSubgroup × K → G := fun z => (z.1 : G) * (z.2 : G)
  have hf : Function.Bijective f := by
    refine ⟨Subgroup.mul_injective_of_disjoint d.disjoint_iwasawaANSubgroup_maximalCompact, ?_⟩
    intro g
    obtain ⟨X, Y, k, rfl⟩ := d.exists_iwasawa_factors g
    exact ⟨(⟨_, d.exp_split_mul_exp_nilpotent_mem_iwasawaANSubgroup X Y⟩, k), rfl⟩
  have hproper := Langlands.Archimedean.isProperMap_mul_subgroups d.isClosed_iwasawaANSubgroup
    R.isMaximalCompact.1
  exact (Equiv.ofBijective f hf).toHomeomorphOfContinuousClosed hproper.continuous hproper.isClosedMap

@[simp] theorem iwasawaANCompactHomeomorph_apply (z : d.iwasawaANSubgroup × K) :
    d.iwasawaANCompactHomeomorph z = (z.1 : G) * (z.2 : G) := rfl

/-- The realization of the Iwasawa subgroup by units of the ambient algebra. -/
def iwasawaANSubgroupToUnits : d.iwasawaANSubgroup ≃ₜ* S := by
  let f : d.iwasawaANSubgroup →* S :=
    (R.toUnits.comp d.iwasawaANSubgroup.subtype).codRestrict S fun p => p.property
  have hf : Function.Bijective f := by
    constructor
    · intro p q hpq
      exact Subtype.ext (R.isEmbedding.injective (congrArg Subtype.val hpq))
    · intro s
      obtain ⟨g, hg⟩ := R.iwasawaAN_le_range d.isMaximalAbelian d.direction s.property
      have hmem : g ∈ d.iwasawaANSubgroup := by
        change R.toUnits g ∈ S
        rw [hg]
        exact s.property
      exact ⟨⟨g, hmem⟩, Subtype.ext hg⟩
  let e := MulEquiv.ofBijective f hf
  have hcont : Continuous e :=
    (R.isEmbedding.continuous.comp continuous_subtype_val).subtype_mk _
  have hE : IsInducing e := by
    refine IsInducing.of_comp hcont (continuous_subtype_val : Continuous ((↑) : S → 𝔸ˣ)) ?_
    exact R.isEmbedding.isInducing.comp IsInducing.subtypeVal
  exact
    { toMulEquiv := e
      continuous_toFun := hE.continuous
      continuous_invFun := (e.toEquiv.toHomeomorphOfIsInducing hE).symm.continuous }

@[simp] theorem coe_iwasawaANSubgroupToUnits (p : d.iwasawaANSubgroup) :
    (d.iwasawaANSubgroupToUnits p : 𝔸ˣ) = R.toUnits (p : G) := rfl

theorem iwasawaWeight_iwasawaANSubgroup_mul (p : d.iwasawaANSubgroup) (g : G) :
    d.iwasawaWeight ((p : G) * g) = d.iwasawaWeight (p : G) * d.iwasawaWeight g := by
  obtain ⟨X, Y, hp⟩ := d.exists_exp_factors_iwasawaANSubgroup p
  rw [hp, d.iwasawaWeight_exp_mul]
  congr 1
  unfold iwasawaWeight
  congr 1
  congr 1
  simpa only [Subgroup.coe_one, mul_one] using (d.projection_factors X Y (1 : K)).symm

end Langlands.RealReductive.RealReductiveGroup.IwasawaCoordinates
