import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.Geometry.Manifold.LinearLieGroup.ConjugationPushforward
import Langlands.Representation.RealReductive.CartanRegularCurve
import Langlands.Representation.RealReductive.RegularHaar

/-! # The linear realization of a Cartan subgroup -/

noncomputable section

open Langlands.LinearLieGroup MeasureTheory MeasureTheory.Measure Set Topology

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

open private zeroExpStructure isClosed_zeroToUnits_range from Langlands.Representation.RealReductive.Schwartz
open private commute_of_forall_commute_exp mem_of_commute_cartanSubalgebra from Langlands.Representation.RealReductive.CartanSubgroupNormalizer

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

variable (h : LieSubalgebra ℝ R.lieAlgebra)

private def cartanUnitsHom : R.cartanSubgroup h →* Aˣ :=
  R.zeroGroupToUnits.comp (R.cartanSubgroup h).subtype

private theorem isClosedEmbedding_cartanUnitsHom : IsClosedEmbedding (R.cartanUnitsHom h) :=
  R.isClosedEmbedding_zeroGroupToUnits.comp (R.isClosed_cartanSubgroup h).isClosedEmbedding_subtypeVal

/-- The given linear realization restricted to the Cartan subgroup. -/
def cartanUnitsSubgroup : Subgroup Aˣ := (R.cartanUnitsHom h).range

theorem isClosed_cartanUnitsSubgroup : IsClosed (R.cartanUnitsSubgroup h : Set Aˣ) :=
  (R.isClosedEmbedding_cartanUnitsHom h).isClosed_range

/-- The identification of the zero group with its image in the units of the ambient algebra. -/
def zeroGroupUnitsEquiv : R.zeroGroup ≃ₜ* R.zeroGroupToUnits.range :=
  rangeHomeomorph R.isClosedEmbedding_zeroGroupToUnits

/-- The Cartan subgroup in the linear realization of the zero group. -/
def cartanRangeSubgroup : Subgroup R.zeroGroupToUnits.range :=
  (R.cartanUnitsSubgroup h).comap R.zeroGroupToUnits.range.subtype

@[simp] theorem zeroGroupUnitsEquiv_mem_cartanRangeSubgroup (x : R.zeroGroup) :
    R.zeroGroupUnitsEquiv x ∈ R.cartanRangeSubgroup h ↔ x ∈ R.cartanSubgroup h := by
  change R.zeroGroupToUnits x ∈ (R.cartanUnitsHom h).range ↔ _
  constructor
  · rintro ⟨y, hy⟩
    have he : (y : R.zeroGroup) = x := R.isClosedEmbedding_zeroGroupToUnits.injective hy
    exact he ▸ y.property
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

/-- The identification of the Cartan subgroups in the original group and its linear image. -/
def cartanRangeEquiv : R.cartanSubgroup h ≃ₜ* R.cartanRangeSubgroup h :=
  QuotientIntegration.subgroupContinuousMulEquiv R.zeroGroupUnitsEquiv _ _
    (R.zeroGroupUnitsEquiv_mem_cartanRangeSubgroup h)

theorem isExpLieAlgebra_zeroGroupUnits :
    IsExpLieAlgebra R.zeroGroupToUnits.range R.zeroGroupLieAlgebra :=
  zeroExpStructure R

private theorem mem_zeroGroupLieAlgebra_iff {X : A} :
    X ∈ R.zeroGroupLieAlgebra ↔ ∀ t : ℝ, expUnit A (t • X) ∈ R.zeroGroupToUnits.range :=
  mem_lieSubmodule (isClosed_zeroToUnits_range R)

private theorem zeroGroupLieAlgebra_le :
    R.zeroGroupLieAlgebra ≤ R.lieAlgebra.toSubmodule := by
  intro X hX
  apply R.mem_lieAlgebra.mpr
  intro t
  obtain ⟨g, hg⟩ := R.mem_zeroGroupLieAlgebra_iff.mp hX t
  exact ⟨g, congrArg Units.val hg⟩

/-- The inclusion of the Lie algebra of the zero group into the full Lie algebra. -/
def zeroLieAlgebraInclusion : R.zeroGroupLieAlgebra →ₗ[ℝ] R.lieAlgebra :=
  Submodule.inclusion R.zeroGroupLieAlgebra_le

theorem zeroLieAlgebraInclusion_injective : Function.Injective R.zeroLieAlgebraInclusion :=
  Submodule.inclusion_injective _

@[simp] theorem zeroLieAlgebraInclusion_mem_lieZeroGroup (X : R.zeroGroupLieAlgebra) :
    R.zeroLieAlgebraInclusion X ∈ R.lieZeroGroup := by
  intro t
  obtain ⟨g, hg⟩ := R.mem_zeroGroupLieAlgebra_iff.mp X.property t
  have he : (g : G) = R.exp (t • R.zeroLieAlgebraInclusion X) :=
    R.toUnits_injective (hg.trans (R.toUnits_exp (t • R.zeroLieAlgebraInclusion X)).symm)
  exact he ▸ g.property

theorem range_zeroLieAlgebraInclusion :
    LinearMap.range R.zeroLieAlgebraInclusion = R.lieZeroGroup := by
  ext X
  refine ⟨fun ⟨Y, hY⟩ => hY ▸ R.zeroLieAlgebraInclusion_mem_lieZeroGroup Y, fun hX => ?_⟩
  refine ⟨⟨X, R.mem_zeroGroupLieAlgebra_iff.mpr fun t => ?_⟩, rfl⟩
  exact ⟨⟨R.exp (t • X), hX t⟩, R.toUnits_exp _⟩

/-- The Cartan subgroup's Lie algebra, as a subspace of the Lie algebra of the zero group. -/
def cartanLieSubmoduleInZeroGroup : Submodule ℝ R.zeroGroupLieAlgebra :=
  h.toSubmodule.comap R.zeroLieAlgebraInclusion

variable {h}

private theorem cartanUnitsLieSubmodule_eq (hh : R.IsCartanSubalgebra h) :
    lieSubmodule (R.cartanUnitsSubgroup h) (R.isClosed_cartanUnitsSubgroup h) =
      (R.cartanLieSubmoduleInZeroGroup h).map R.zeroGroupLieAlgebra.subtype := by
  ext X
  rw [mem_lieSubmodule, Submodule.mem_map]
  constructor
  · intro hX
    have hZ : X ∈ R.zeroGroupLieAlgebra := R.mem_zeroGroupLieAlgebra_iff.mpr fun t => by
      obtain ⟨g, hg⟩ := hX t
      exact ⟨g, hg⟩
    refine ⟨⟨X, hZ⟩, ?_, rfl⟩
    change R.zeroLieAlgebraInclusion ⟨X, hZ⟩ ∈ h
    apply mem_of_commute_cartanSubalgebra R hh
    intro Y hY
    apply commute_of_forall_commute_exp
    intro t
    obtain ⟨g, hg⟩ := hX t
    have hc := (R.adjoint_eq_self_iff_commute _ Y).mp (R.mem_cartanSubgroup.mp g.property Y hY)
    change R.toUnits (g : G) = expUnit A (t • X) at hg
    rwa [hg, coe_expUnit] at hc
  · rintro ⟨Y, hY, rfl⟩ t
    let X := R.zeroLieAlgebraInclusion Y
    let g : R.zeroGroup := ⟨R.exp (t • X), R.zeroLieAlgebraInclusion_mem_lieZeroGroup Y t⟩
    have hg : g ∈ R.cartanSubgroup h := by
      apply R.mem_cartanSubgroup.mpr
      intro T hT
      apply (R.adjoint_eq_self_iff_commute _ T).mpr
      change Commute (R.toUnits (R.exp (t • X)) : A) (T : A)
      rw [R.coe_toUnits_exp, SetLike.val_smul]
      exact ((R.commute_of_mem_cartan hh hY hT).smul_left t).exp_left
    exact ⟨⟨g, hg⟩, R.toUnits_exp _⟩

private theorem isExpLieAlgebra_cartanUnits (hh : R.IsCartanSubalgebra h) :
    IsExpLieAlgebra (R.cartanUnitsSubgroup h)
      ((R.cartanLieSubmoduleInZeroGroup h).map R.zeroGroupLieAlgebra.subtype) :=
  R.cartanUnitsLieSubmodule_eq hh ▸ isExpLieAlgebra_of_isClosed _ (R.isClosed_cartanUnitsSubgroup h)

/-- The linear Cartan subgroup is an abelian exponential Lie subgroup of the zero group. -/
theorem isAbelianLieSubgroup_cartanRange (hR : R.IsConnectedRealPoints) (hh : R.IsCartanSubalgebra h) :
    R.isExpLieAlgebra_zeroGroupUnits.IsAbelianLieSubgroup
      (R.cartanRangeSubgroup h) (R.cartanLieSubmoduleInZeroGroup h) := by
  let e := R.zeroGroupUnitsEquiv
  let hc := R.isExpLieAlgebra_cartanUnits hh
  have mem_symm (a : R.zeroGroupToUnits.range) (ha : a ∈ R.cartanRangeSubgroup h) :
      e.symm a ∈ R.cartanSubgroup h := by
    apply (R.zeroGroupUnitsEquiv_mem_cartanRangeSubgroup h _).mp
    change e (e.symm a) ∈ R.cartanRangeSubgroup h
    rwa [e.apply_symm_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Y hY
    exact hc.expUnit_mem _ ⟨Y, hY, rfl⟩
  · intro ε hε
    let U := hc.nhd ∩ Metric.ball (0 : A) ε
    let V := expPartialHomeomorph A '' U
    have hV : IsOpen V :=
      (expPartialHomeomorph A).isOpen_image_of_subset_source
        (hc.isOpen_nhd.inter Metric.isOpen_ball) (fun _ hx => hc.nhd_subset hx.1)
    have h1 : (1 : A) ∈ V :=
      ⟨0, ⟨hc.zero_mem_nhd, Metric.mem_ball_self hε⟩, NormedSpace.exp_zero⟩
    refine ⟨_, (hV.preimage (continuous_val_val R.zeroGroupToUnits.range)).mem_nhds h1, ?_⟩
    intro a ha haN
    obtain ⟨Y, hY, he⟩ := haN
    have hYu : expUnit A Y = (a : Aˣ) := Units.ext he
    have hYW := hc.mem_of_mem_nhd hY.1 (hYu ▸ ha)
    obtain ⟨Z, hZ, rfl⟩ := hYW
    exact ⟨Z, hZ, by simpa [Metric.mem_ball, dist_zero_right] using hY.2, Subtype.ext hYu.symm⟩
  · intro a ha b hb
    apply e.symm.injective
    simpa only [map_mul] using (R.commute_of_mem_cartanSubgroup hR hh (mem_symm a ha) (mem_symm b hb)).eq
  · intro Y hY Z hZ
    exact R.commute_of_mem_cartan hh hY hZ
  · intro a ha Y hY
    have he := R.mem_cartanSubgroup.mp (mem_symm a ha) (R.zeroLieAlgebraInclusion Y) hY
    apply Subtype.ext
    rw [IsExpLieAlgebra.adjoint_val]
    have hva : (a : Aˣ) = R.toUnits (e.symm a : G) :=
      congrArg Subtype.val (e.apply_symm_apply a).symm
    rw [hva]
    exact congrArg Subtype.val he

/-- Regular elements have full Haar measure in each Cartan subgroup. -/
theorem ae_isRegular_cartanSubgroup (hR : R.IsConnectedRealPoints) (hh : R.IsCartanSubalgebra h)
    (μ : Measure (R.cartanSubgroup h))
    [IsHaarMeasure μ] : ∀ᵐ γ : R.cartanSubgroup h ∂μ, R.IsRegular (γ : G) := by
  let H := R.cartanUnitsSubgroup h
  let e : R.cartanSubgroup h ≃ₜ* H := rangeHomeomorph (R.isClosedEmbedding_cartanUnitsHom h)
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  have : IsHaarMeasure (μ.map e) := e.isHaarMeasure_map μ
  let p := R.weylDiscriminantNumerator
  have hp : AnalyticOnNhd ℝ p.val univ :=
    analyticOnNhd_comp_of_mem_polynomialFunctions analyticOnNhd_id p.property
  have hne (z : H) : ∃ x ∈ connectedComponent z, p.val (x : Aˣ) ≠ 0 := by
    obtain ⟨x, hx, hr⟩ := R.exists_isRegular_mem_cartanSubgroup_connectedComponent hR hh (e.symm z)
    refine ⟨e x, ?_, (R.isRegular_iff_weylDiscriminantNumerator_ne_zero (x : G)).mp hr⟩
    have hc := e.continuous.image_connectedComponent_subset (e.symm z) (mem_image_of_mem e hx)
    change e x ∈ connectedComponent (e (e.symm z)) at hc
    rwa [e.apply_symm_apply] at hc
  have hae := (R.isExpLieAlgebra_cartanUnits hh).ae_ne_zero_of_analytic (μ.map e) hp hne
  have hme : Measurable e := e.continuous.measurable
  filter_upwards [ae_of_ae_map hme.aemeasurable hae] with z hz
  exact (R.isRegular_iff_weylDiscriminantNumerator_ne_zero (z : G)).mpr hz

end Langlands.RealReductive.RealReductiveGroup
