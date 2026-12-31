import Langlands.Representation.CuspidalInduction.GermOrder
import Langlands.Geometry.Building.ValuationApartmentMetric
/-! Actual connected transport on the fixed rational KP building. Keep
the connected subgroup, compact stabilizer and full fixer separate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise
namespace CuspidalInduction.Connected
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (D : ParahoricBuildingData G)

def K (x : D.ReducedBuilding) : Subgroup (rationalPoints G) :=
  D.zeroSubgroup ⊓ D.fixer x

theorem fixes (x : D.ReducedBuilding) :
    K D x ≤ MulAction.stabilizer (rationalPoints G) x :=
  fun _ hg => MulAction.mem_stabilizer_iff.mpr (D.mem_fixer.mp hg.2)

theorem belongs {x : D.ReducedBuilding} {k : rationalPoints G} :
    k ∈ K D x ↔ k ∈ D.zeroSubgroup ∧ k • x = x :=
  and_congr_right fun _ => D.mem_fixer


/-- The exact portions of connected apartment transport, the two-point
building property and the chart axioms used for wall opposition. -/
structure Transport : Prop where
  injective : Function.Injective D.apartmentMap
  normalizer : D.HasNormalizerApartmentStabilizer
  common : ∀ x y, ∃ B, D.IsApartment B ∧ x ∈ B ∧ y ∈ B
  standard : ∀ x, K D (D.apartmentMap x) = D.parahoricAt x
  change : ∀ {A B}, D.IsApartment A → D.IsApartment B →
    ∃ g : rationalPoints G, g • A = B ∧ ∀ x ∈ A ∩ B, g ∈ K D x

variable {D} (tr : Transport D)
include tr

theorem carries {A B : Set D.ReducedBuilding}
    (ha : D.IsApartment A) (hb : D.IsApartment B)
    {x : D.ReducedBuilding} (hx : x ∈ A ∩ B) :
    ∃ g ∈ K D x, g • A = B ∧ ∀ y ∈ A ∩ B, g • y = y := by
  obtain ⟨g,eq,all⟩ := tr.change ha hb
  exact ⟨g,all _ hx,eq,fun y hy => ((belongs D).mp (all y hy)).2⟩

end CuspidalInduction.Connected
