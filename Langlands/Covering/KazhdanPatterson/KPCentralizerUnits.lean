import Langlands.BaseChange.SubgroupCharacter.SubgroupCompactTraceLocalization
import Langlands.Covering.KazhdanPatterson.LocalSplitTopology
import Langlands.GroupTheory.CentralCocycle

/-! # Projection of a lifted centralizer to the fixed algebra units -/

namespace Langlands.KazhdanPatterson

open Function Set Filter _root_.Topology
open BaseChange
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {F A R : Type*} [Field F] [Ring R] [Algebra F R] [CommGroup A]
  (σ : CentralTwoCocycle Rˣ A) (s : σ.Extension)

local notation "S" => adjointFixedAlgebra (unitConjugationAlgEquiv (F := F) (projection σ s))
local notation "H" => Subgroup.centralizer (Singleton.singleton s)
local notation "j" => RingHom.toMonoidHom (AlgHom.toRingHom (Subalgebra.val S))
local notation "i" => Units.map j

private theorem mem_fixed_of_commute {u : Rˣ} (hu : Commute (projection σ s) u) :
    (u : R) ∈ S := by
  have h : projection σ s * u * (projection σ s)⁻¹ = u := by
    rw [hu.eq, mul_inv_cancel_right]
  exact congrArg Units.val h

private theorem commute_unitsMap_fixed (u : Sˣ) : Commute (projection σ s) (i u) := by
  have h : projection σ s * i u * (projection σ s)⁻¹ = i u :=
    Units.ext (by exact u.val.property)
  exact (mul_inv_eq_iff_eq_mul.mp h)

/-- Project the centralizer of the chosen lift to the units of the fixed algebra of its image. -/
def kpCentralizerUnits : H →* Sˣ where
  toFun x := by
    let u := projection σ x.val
    have hx : Commute s x.val := (Subgroup.mem_centralizer_singleton_iff.mp x.property).symm
    have hu : Commute (projection σ s) u := hx.map (projection σ)
    exact
      { val := ⟨(u : R), mem_fixed_of_commute σ s hu⟩
        inv := ⟨((u⁻¹ : Rˣ) : R), mem_fixed_of_commute σ s hu.inv_right⟩
        val_inv := Subtype.ext u.val_inv
        inv_val := Subtype.ext u.inv_val }
  map_one' := Units.ext (Subtype.ext (congrArg Units.val (map_one (projection σ))))
  map_mul' x y :=
    Units.ext (Subtype.ext (congrArg Units.val (map_mul (projection σ) x.val y.val)))

@[simp] theorem unitsMap_kpCentralizerUnits (x : H) :
    i (kpCentralizerUnits (F := F) σ s x) = projection σ x.val := Units.ext rfl

/-- Fixed units in the image are precisely those admitting a lift centralizing `s`. -/
theorem mem_range_kpCentralizerUnits_iff (u : Sˣ) :
    u ∈ (kpCentralizerUnits (F := F) σ s).range ↔
      ∃ x : σ.Extension, Commute s x ∧ projection σ x = i u := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.val, (Subgroup.mem_centralizer_singleton_iff.mp x.property).symm,
      (unitsMap_kpCentralizerUnits (F := F) σ s x).symm⟩
  · rintro ⟨x, hx, hu⟩
    let y : H := ⟨x, Subgroup.mem_centralizer_singleton_iff.mpr hx.eq.symm⟩
    refine ⟨y, (Units.map_injective (f := j) Subtype.val_injective) ?_⟩
    exact (unitsMap_kpCentralizerUnits (F := F) σ s y).trans hu

variable [TopologicalSpace R] [IsTopologicalRing R]

theorem continuous_kpCentralizerUnits (D : LocalSplitData (projection σ)) :
    letI : TopologicalSpace σ.Extension := D.topology
    Continuous (kpCentralizerUnits (F := F) σ s) := by
  let : TopologicalSpace σ.Extension := D.topology
  have hp := D.continuous_projection.comp (continuous_subtype_val : Continuous ((↑) : H → _))
  exact Units.continuous_iff.mpr
    ⟨(Units.continuous_val.comp hp).subtype_mk _,
      (Units.continuous_coe_inv.comp hp).subtype_mk _⟩

/-- The projection of the lifted centralizer is open in the fixed unit group. -/
theorem isOpenMap_kpCentralizerUnits (D : LocalSplitData (projection σ)) :
    letI : TopologicalSpace σ.Extension := D.topology
    IsOpenMap (kpCentralizerUnits (F := F) σ s) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  apply IsTopologicalGroup.isOpenMap_iff_nhds_one.mpr
  intro V hV
  change (kpCentralizerUnits (F := F) σ s) ⁻¹' V ∈ 𝓝 (1 : H) at hV
  obtain ⟨U, hU, hUV⟩ := (mem_nhds_subtype (H : Set σ.Extension) 1 _).mp hV
  obtain ⟨U₀, hU₀U, hU₀, h1U₀⟩ := mem_nhds_iff.mp hU
  let L : Set σ.Extension := range D.lift
  let c (x : σ.Extension) := s * x * s⁻¹
  let W := (U₀ ∩ L) ∩ c ⁻¹' L
  have hL : IsOpen L := D.isOpenEmbedding_lift.isOpen_range
  have hc : Continuous c := (continuous_const.mul continuous_id).mul continuous_const
  have hW : IsOpen W := (hU₀.inter hL).inter (hL.preimage hc)
  have h1L : (1 : σ.Extension) ∈ L := ⟨1, map_one D.lift⟩
  have h1W : (1 : σ.Extension) ∈ W := ⟨⟨h1U₀, h1L⟩, by simpa [c] using h1L⟩
  have hi : Continuous (i : Sˣ → Rˣ) := Units.continuous_map continuous_subtype_val
  have hN : i ⁻¹' (projection σ '' W) ∈ 𝓝 (1 : Sˣ) :=
    ((D.isOpenMap_projection _ hW).preimage hi).mem_nhds
      (show i (1 : Sˣ) ∈ projection σ '' W from
        ⟨1, h1W, (map_one (projection σ)).trans (map_one i).symm⟩)
  refine mem_of_superset hN ?_
  rintro u ⟨x, ⟨⟨hxU₀, hxL⟩, hcxL⟩, hxu⟩
  have hcx : projection σ (c x) = projection σ x := by
    have hu := commute_unitsMap_fixed σ s u
    change projection σ (s * x * s⁻¹) = projection σ x
    rw [map_mul, map_mul, map_inv, hxu, hu.eq, mul_inv_cancel_right]
  obtain ⟨a, ha⟩ := hxL
  obtain ⟨b, hb⟩ := hcxL
  have hab : b = a := Subtype.ext (by
    rw [← D.projects b, ← D.projects a, hb, ha, hcx])
  have hcomm : Commute s x := by
    apply mul_inv_eq_iff_eq_mul.mp
    change c x = x
    rw [← hb, hab, ha]
  let y : H := ⟨x, Subgroup.mem_centralizer_singleton_iff.mpr hcomm.eq.symm⟩
  have hy : kpCentralizerUnits (F := F) σ s y = u :=
    Units.map_injective (f := j) Subtype.val_injective
      ((unitsMap_kpCentralizerUnits (F := F) σ s y).trans hxu)
  exact hy ▸ hUV (hU₀U hxU₀)

end Langlands.KazhdanPatterson
