import Langlands.Representation.CuspidalInduction.MiddleAtWall
import Langlands.Representation.CuspidalInduction.CompactMiddle
import Langlands.Representation.CuspidalInduction.InnerOrder
import Langlands.Representation.CuspidalInduction.RayRoute
/-! A standard apartment with its actual strict subgroups. The
direction of a flat is chosen once, independently of the point. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise
namespace CuspidalInduction.RootMotion
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {D : ParahoricBuildingData G}



open Langlands.GroupScheme.RealTorusSpace
open scoped NNReal
variable {Z : D.CentralizerFiltration} (A : RootData Z)
open Langlands.AlgebraicGeometry.PointTopology

attribute [local instance] affineSource pointTopology

structure Slice (D : ParahoricBuildingData G) (Z : D.CentralizerFiltration) (r : ℝ≥0)
    (K : D.ReducedBuilding → Subgroup (rationalPoints G)) : Prop where
  data : RootData Z
  blocks : BlocksOrdered D
  strict : ∀ y : D.Apartment, K (D.apartmentMap y) = Z.moyPrasadPlus y r
  compact : ∀ y : D.Apartment, IsCompact (Z.moyPrasadPlus y r : Set (rationalPoints G))

namespace Slice
variable {K : D.ReducedBuilding → Subgroup (rationalPoints G)} {r : ℝ≥0}
    (B : Slice D Z r K) {x y : D.Apartment} {v w : TranslationSpace D.i}

def localPoint (B : Slice D Z r K) (v : TranslationSpace D.i) (y : D.Apartment)
    {L : Subgroup (rationalPoints G)} (eq : L = middle D.i v ⊓ Z.moyPrasadPlus y r) :
    AtPoint (K (D.apartmentMap y)) L (positive D.i v) (positive D.i (-v)) := by
  rw [eq,B.strict]
  exact strict_point B.data y r v

def localInner (B : Slice D Z r K) (y : D.Apartment) (p : parallel (P := D) v w)
    {L : Subgroup (rationalPoints G)} (eq : L = middle D.i v ⊓ Z.moyPrasadPlus y r) :
    AtPoint (middle D.i w ⊓ Z.moyPrasadPlus y r) L (positive D.i v) (positive D.i (-v)) := by
  rw [eq]
  exact inner_point B.data B.blocks y r p

structure Plane (D : ParahoricBuildingData G) where
  base : D.Apartment
  pts : Set D.Apartment
  dir : TranslationSpace D.i
  parallel : ∀ y ∈ pts, RootMotion.parallel (P := D) dir (y -ᵥ base)

def model (B : Slice D Z r K) (P : Plane D) : FlatModel K where
  pts := D.apartmentMap '' P.pts
  L := middle D.i P.dir ⊓ Z.moyPrasadPlus P.base r
  U := positive D.i P.dir
  Q := positive D.i (-P.dir)
  compact := compact_middle (P := D) P.dir (strict_order B.data _ _ _) (B.compact P.base)
  atPt t ht := by
    let a := Classical.choose ht
    have ha : a ∈ P.pts ∧ D.apartmentMap a = t := Classical.choose_spec ht
    rw [← ha.2]
    exact B.localPoint P.dir a (middle_strict B.data r (P.parallel a ha.1))

theorem inside (B : Slice D Z r K) (P : Plane D) {y : D.Apartment} (hy : y ∈ P.pts) :
    D.apartmentMap y ∈ (B.model P).pts :=
  ⟨y,hy,rfl⟩

theorem at_middle (B : Slice D Z r K) (P : Plane D) {y : D.Apartment} (hy : y ∈ P.pts) :
    (B.model P).L = middle D.i P.dir ⊓ Z.moyPrasadPlus y r :=
  middle_strict B.data r (P.parallel y hy)

end Slice
end CuspidalInduction.RootMotion
