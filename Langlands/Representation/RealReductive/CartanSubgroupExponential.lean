import Langlands.Representation.RealReductive.CartanWeylSubgroup
import Langlands.Representation.RealReductive.InvariantIntegralRegularityStatement

/-! # The exponential on a Cartan subgroup -/

noncomputable section

open Langlands.LinearLieGroup Filter Set Topology

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

open private zeroRangeEquiv zeroExpStructure from Langlands.Representation.RealReductive.Schwartz

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {h : LieSubalgebra ℝ R.lieAlgebra}

private def cartanZeroInclusion : R.cartanZeroLieAlgebra h →ₗ[ℝ] R.zeroGroupLieAlgebra :=
  Submodule.inclusion inf_le_right

private theorem cartanZeroInclusion_mem (Y : R.cartanZeroLieAlgebra h) :
    R.cartanZeroInclusion Y ∈ R.cartanLieSubmoduleInZeroGroup h := by
  obtain ⟨X, hX⟩ := (Submodule.mem_inf.mp Y.2).1
  change R.zeroLieAlgebraInclusion (R.cartanZeroInclusion Y) ∈ h
  have he : (X : R.lieAlgebra) = R.zeroLieAlgebraInclusion (R.cartanZeroInclusion Y) :=
    Subtype.ext hX
  exact he ▸ X.2

private theorem zeroGroupUnitsEquiv_cartanZeroExp (Y : R.cartanZeroLieAlgebra h) :
    R.zeroGroupUnitsEquiv (R.cartanZeroExp h Y) =
      R.isExpLieAlgebra_zeroGroupUnits.expG (R.cartanZeroInclusion Y) := by
  exact (zeroRangeEquiv R).apply_symm_apply _

/-- The Cartan exponential with values in the Cartan subgroup. -/
def cartanZeroExpToSubgroup (hR : R.IsConnectedRealPoints) (hh : R.IsCartanSubalgebra h)
    (Y : R.cartanZeroLieAlgebra h) : R.cartanSubgroup h :=
  ⟨R.cartanZeroExp h Y, (R.zeroGroupUnitsEquiv_mem_cartanRangeSubgroup h _).mp <| by
    rw [R.zeroGroupUnitsEquiv_cartanZeroExp]
    exact (R.isAbelianLieSubgroup_cartanRange hR hh).expG_mem _ (R.cartanZeroInclusion_mem Y)⟩

private theorem continuous_cartanZeroExpToSubgroup (hR : R.IsConnectedRealPoints)
    (hh : R.IsCartanSubalgebra h) : Continuous (R.cartanZeroExpToSubgroup hR hh) := by
  have hc : Continuous (R.cartanZeroInclusion (h := h)) := continuous_subtype_val.subtype_mk _
  exact ((zeroRangeEquiv R).symm.continuous.comp
    ((zeroExpStructure R).continuous_expG.comp hc)).subtype_mk _

private theorem cartanZeroExpToSubgroup_add (hR : R.IsConnectedRealPoints)
    (hh : R.IsCartanSubalgebra h) (X Y : R.cartanZeroLieAlgebra h) :
    R.cartanZeroExpToSubgroup hR hh (X + Y) =
      R.cartanZeroExpToSubgroup hR hh X * R.cartanZeroExpToSubgroup hR hh Y := by
  apply Subtype.ext
  apply R.zeroGroupUnitsEquiv.injective
  change R.zeroGroupUnitsEquiv (R.cartanZeroExp h (X + Y)) =
    R.zeroGroupUnitsEquiv (R.cartanZeroExp h X * R.cartanZeroExp h Y)
  simp only [map_mul, R.zeroGroupUnitsEquiv_cartanZeroExp, map_add]
  apply Subtype.ext
  apply Units.ext
  simp only [IsExpLieAlgebra.coe_expG, Submodule.coe_add]
  exact exp_add_of_commute'
    ((R.isAbelianLieSubgroup_cartanRange hR hh).commute _ (R.cartanZeroInclusion_mem X)
      _ (R.cartanZeroInclusion_mem Y))

/-- The range of the Cartan exponential is the Cartan subgroup's identity component. -/
theorem range_cartanZeroExpToSubgroup (hR : R.IsConnectedRealPoints)
    (hh : R.IsCartanSubalgebra h) :
    Set.range (R.cartanZeroExpToSubgroup hR hh) = connectedComponent (1 : R.cartanSubgroup h) := by
  let f := R.cartanZeroExpToSubgroup hR hh
  have hone : f 0 = 1 := by
    apply Subtype.ext
    apply R.zeroGroupUnitsEquiv.injective
    change R.zeroGroupUnitsEquiv (R.cartanZeroExp h 0) = R.zeroGroupUnitsEquiv 1
    rw [R.zeroGroupUnitsEquiv_cartanZeroExp, map_zero, IsExpLieAlgebra.expG_zero, map_one]
  let E : Subgroup (R.cartanSubgroup h) :=
    { carrier := Set.range f
      one_mem' := ⟨0, hone⟩
      mul_mem' := by
        rintro _ _ ⟨X, rfl⟩ ⟨Y, rfl⟩
        exact ⟨X + Y, R.cartanZeroExpToSubgroup_add hR hh X Y⟩
      inv_mem' := by
        rintro _ ⟨X, rfl⟩
        refine ⟨-X, eq_inv_of_mul_eq_one_left ?_⟩
        rw [← R.cartanZeroExpToSubgroup_add hR hh, neg_add_cancel]
        exact hone }
  obtain ⟨N, hN, hNexp⟩ := (R.isAbelianLieSubgroup_cartanRange hR hh).exists_nhds 1 zero_lt_one
  let e (x : R.cartanSubgroup h) := R.zeroGroupUnitsEquiv (x : R.zeroGroup)
  have he : Continuous e := R.zeroGroupUnitsEquiv.continuous.comp continuous_subtype_val
  have heN : e ⁻¹' N ∈ 𝓝 (1 : R.cartanSubgroup h) :=
    he.tendsto' 1 1 (R.zeroGroupUnitsEquiv.map_one) hN
  have hE : IsOpen (E : Set (R.cartanSubgroup h)) := by
    apply E.isOpen_of_mem_nhds (Filter.mem_of_superset heN ?_)
    intro x hx
    have hxH := (R.zeroGroupUnitsEquiv_mem_cartanRangeSubgroup h _).mpr x.2
    obtain ⟨Y, hY, _, heY⟩ := hNexp (e x) hxH hx
    change R.zeroLieAlgebraInclusion Y ∈ h at hY
    let X : R.cartanZeroLieAlgebra h :=
      ⟨(Y : A), Submodule.mem_inf.mpr ⟨⟨⟨R.zeroLieAlgebraInclusion Y, hY⟩, rfl⟩, Y.2⟩⟩
    refine ⟨X, Subtype.ext (R.zeroGroupUnitsEquiv.injective ?_)⟩
    change R.zeroGroupUnitsEquiv (R.cartanZeroExp h X) = e x
    exact (R.zeroGroupUnitsEquiv_cartanZeroExp X).trans heY.symm
  have hpre : IsPreconnected (E : Set (R.cartanSubgroup h)) :=
    isPreconnected_range (R.continuous_cartanZeroExpToSubgroup hR hh)
  have hclopen : IsClopen (E : Set (R.cartanSubgroup h)) := ⟨E.isClosed_of_isOpen hE, hE⟩
  exact (hpre.subset_connectedComponent E.one_mem).antisymm
    (hclopen.connectedComponent_subset E.one_mem)

/-- Each point of the Cartan subgroup's identity component is a Cartan exponential. -/
theorem exists_cartanZeroExp_of_mem_connectedComponent (hR : R.IsConnectedRealPoints)
    (hh : R.IsCartanSubalgebra h) {x : R.cartanSubgroup h}
    (hx : x ∈ connectedComponent (1 : R.cartanSubgroup h)) :
    ∃ Y, R.cartanZeroExp h Y = (x : R.zeroGroup) := by
  rw [← R.range_cartanZeroExpToSubgroup hR hh] at hx
  obtain ⟨Y, hY⟩ := hx
  exact ⟨Y, congrArg Subtype.val hY⟩

/-- The Cartan exponential is onto a connected Cartan subgroup. -/
theorem exists_cartanZeroExp_of_connectedSpace (hR : R.IsConnectedRealPoints)
    (hh : R.IsCartanSubalgebra h) [ConnectedSpace (R.cartanSubgroup h)] (x : R.cartanSubgroup h) :
    ∃ Y, R.cartanZeroExp h Y = (x : R.zeroGroup) :=
  R.exists_cartanZeroExp_of_mem_connectedComponent hR hh
    (by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact Set.mem_univ _)

end Langlands.RealReductive.RealReductiveGroup
