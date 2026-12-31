import Langlands.Representation.CuspidalInduction.DepthCuts

/-! At each retained depth the actual two Moy–Prasad groups are
constant on a sign cell. For the strict group, take the directed
supremum on the centralizer and the strict subgroup of each root. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise NNReal
namespace CuspidalInduction.RootMotion.Actual
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology Filter Topology
attribute [local instance] affineSource pointTopology
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {D : ParahoricBuildingData G} (h : ChartData D)
open ValuationBuildingData AffineRootSystem

variable (Zf : D.CentralizerFiltration)

theorem strict_generators (x : D.Apartment) (s : ℝ≥0) :
    Zf.moyPrasadPlus x s =
      (⨆ t > s, Zf.image t) ⊔
      ⨆ a : relativeRoots D.i, D.apartment.filtrationPlus x a.val s := by
  apply le_antisymm
  · apply iSup₂_le
    intro t ht
    rw [kp_weak]
    apply sup_le_sup (le_iSup₂_of_le t ht le_rfl)
    exact iSup_mono fun a => D.apartment.filtration_le_filtrationPlus x a.val
      (NNReal.coe_lt_coe.mpr ht)
  apply sup_le
  · exact iSup₂_le fun t ht => (Zf.image_le_moyPrasad x t).trans (le_iSup₂_of_le t ht le_rfl)
  apply iSup_le
  intro a
  apply iSup_le
  intro t
  let u : ℝ≥0 := ⟨t.val,s.coe_nonneg.trans (le_of_lt t.property)⟩
  have hu : s < u := t.property
  exact (Zf.filtration_le_moyPrasad x a u).trans (le_iSup₂_of_le u hu le_rfl)

variable {L : List ℝ≥0} {x y : D.Apartment} {r : ℝ≥0}

theorem apartment_const (hr : r ∈ L) (rel : facetRel (cuts D L) x y) :
    Zf.moyPrasad x r = Zf.moyPrasad y r ∧
      Zf.moyPrasadPlus x r = Zf.moyPrasadPlus y r := by
  constructor
  · rw [kp_weak,kp_weak]
    exact congrArg (Zf.image r ⊔ ·) (iSup_congr fun a => (root_const hr rel a).1)
  rw [strict_generators,strict_generators]
  exact congrArg ((⨆ t > r, Zf.image t) ⊔ ·) (iSup_congr fun a => (root_const hr rel a).2)

theorem translated_const (g : rationalPoints G) (hr : r ∈ L) (rel : facetRel (cuts D L) x y) :
    weak h (g • D.apartmentMap x) r = weak h (g • D.apartmentMap y) r ∧
    strict h (g • D.apartmentMap x) r = strict h (g • D.apartmentMap y) r := by
  obtain ⟨a,b⟩ := apartment_const (Z h) hr rel
  constructor
  · rw [← (weak_conjugate h g _ _).eq_map,← (weak_conjugate h g (D.apartmentMap y) r).eq_map,
      weak_chart,weak_chart,a]
  rw [← (conjugate h g _ _).eq_map,← (conjugate h g (D.apartmentMap y) r).eq_map,chart,chart,b]

end CuspidalInduction.RootMotion.Actual
