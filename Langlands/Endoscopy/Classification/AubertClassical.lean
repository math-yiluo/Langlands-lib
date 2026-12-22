import Langlands.Endoscopy.Classification.AubertCoordinates
import Langlands.Endoscopy.Classification.LocalAubertOperators

/-! # Classical orbit charts for the rational Aubert operators -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification
open PrincipalCuts Langlands.GroupScheme SimultaneousTransfer
open scoped PointInstances
universe u v w i g r o a
variable {k : Type a} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] {L : LocalGroup.{g}}

namespace PrincipalCuts

/-- Inclusion of the entire packet group into its distinguished subgroup when
that subgroup contains every element. -/
def whole (h : ∀ z, z ∈ L.identity) : L.X ≃ₜ* (connected L).X where
  toFun z := ⟨z,h z⟩
  invFun z := z.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_id.subtype_mk h
  continuous_invFun := continuous_subtype_val

theorem whole_haar (h : ∀ z, z ∈ L.identity) :
    Measure.map (whole h) L.haar = (connected L).haar := by
  have he := MeasurableEmbedding.subtype_coe
    (show MeasurableSet (L.identity.toSubgroup : Set L.X) from L.identity.isOpen.measurableSet)
  apply he.map_injective
  erw [Measure.map_map he.measurable (whole h).continuous.measurable, he.map_comap,
    (whole h).symm.surjective.range_eq, Measure.restrict_univ]
  exact Measure.map_id

end PrincipalCuts

namespace LocalGroup.RationalChart
variable (A : RationalChart k) [LocallyOfFiniteType A.G.X.hom]
    (dg : Measure (rationalPoints A.G)) [dg.IsHaarMeasure]

/-- Use an identification with the identity subgroup, also for the full
orthogonal group. The measure used here is the restricted Haar measure. -/
def identityChart (e : A.X ≃ₜ* (connected L).X)
    (hd : dg = A.pointMeasure (L := connected L) e) :
    OrbitChart (Rational.group dg) (connected L) 1 1 where
  e := e
  twist _ := rfl
  haar := by
    change Measure.map e dg = _
    rw [hd]
    exact e.toHomeomorph.toMeasurableEquiv.map_map_symm

/-- Connected rational coordinates from the same model and measure as the operator. -/
def connectedChart (e : A.X ≃ₜ* L.X) (h : ∀ z, z ∈ L.identity)
    (hd : dg = A.pointMeasure (L := L) e) :
    OrbitChart (Rational.group dg) (connected L) 1 1 where
  e := e.trans (whole h)
  twist _ := rfl
  haar := by
    have he : Measure.map e dg = L.haar := by
      rw [hd]
      exact e.toHomeomorph.toMeasurableEquiv.map_map_symm
    erw [← Measure.map_map (whole h).continuous.measurable e.continuous.measurable, he, whole_haar]

end LocalGroup.RationalChart

namespace PacketTable.Operators
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max (a+1) r,o} K} (T : B.Operators k)

/-- The classical chart for a connected entry of the packet operator table. -/
def orbitChart (G : B.C.G) (h : B.C.kind G ≠ .evenO)
    [LocallyOfFiniteType (T.chart G h).G.X.hom]
    (dg : Measure (rationalPoints (T.chart G h).G)) [dg.IsHaarMeasure]
    (hd : dg = (T.chart G h).pointMeasure (L := B.Y.group G) (T.equiv G h)) :
    OrbitChart (Rational.group dg) (connected (B.Y.group G)) 1 1 :=
  (T.chart G h).connectedChart dg (T.equiv G h) (B.Y.connected G h) hd

end PacketTable.Operators
end Langlands.Endoscopy.Classification
