import Langlands.Representation.CuspidalInduction.RayLimit
import Langlands.Representation.CuspidalInduction.PanelStep
import Langlands.Representation.CuspidalInduction.ZeroSupport

/-! A cofinal ray with geometric panels supplies both directions of
every parahoric comparison and exhaustion. There are no group-level
monotonicity or finiteness assumptions on the sampled sequence. -/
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


open AffineRootSystem
open Langlands.GroupScheme.RealTorusSpace
open scoped NNReal
attribute [local instance] affineSource pointTopology
namespace Slice
variable {Z : D.CentralizerFiltration} {K : D.ReducedBuilding → Subgroup (rationalPoints G)}
    {r : ℝ≥0} (B : Slice D Z r K) (P : Plane D) {y z : D.Apartment}
    {w : TranslationSpace D.i}
open Filter

structure Trip (P : Plane D) where
  start : D.Apartment
  travel : TranslationSpace D.i
  parallel : RootMotion.parallel (P := D) P.dir travel
  time : ℕ → ℝ
  mono : Monotone time
  cofinal : Tendsto time atTop atTop
  inside : ∀ i, ray (P := D) start travel (time i) ∈ P.pts
  normal : ℕ → TranslationSpace D.i
  transverse : ∀ i, RootMotion.parallel (P := D) P.dir (normal i)
  cuts : ∀ i, Panel D (ray (P := D) start travel (time i))
    (ray (P := D) start travel (time (i+1))) (normal i)

namespace Trip
variable {P} (T : Trip P) (A : Slice D Z 0 K)
    {x : D.ReducedBuilding}

abbrev coord (i : ℕ) := ray (P := D) T.start T.travel (T.time i)
abbrev point (i : ℕ) := D.apartmentMap (T.coord i)

include A in
theorem exhaust {g : rationalPoints G} (hg : g ∈ positive D.i T.travel) :
    ∃ i, g ∈ K (T.point i) := by
  obtain ⟨i,hi⟩ := exhaust_sequence Z T.start T.travel 0 T.cofinal hg
  refine ⟨i,?_⟩
  rw [point,A.strict]
  exact hi

def route (matchStart : K (T.point 0) = K x) :
    (A.model P).Route x (positive D.i T.travel) (positive D.i (-T.travel)) where
  pt := T.point
  inside i := A.inside P (T.inside i)
  initial := matchStart
  step i := A.direction P (T.inside i) (T.inside (i+1)) T.parallel
    (linear_step A.data 0 T.start T.travel (T.mono (Nat.le_succ i)))
  normal i := positive D.i (T.normal i)
  opposite i := positive D.i (-(T.normal i))
  transverse i := A.direction P (T.inside i) (T.inside (i+1)) (T.transverse i)
    ((T.cuts i).step A.data)
  exhaust _ hg := T.exhaust A hg

def ClearAt (seg : D.ReducedBuilding → D.ReducedBuilding → Set D.ReducedBuilding)
    (R : Set D.ReducedBuilding) (i : ℕ) : Prop :=
  ∀ m ∈ positive D.i (T.normal i) ⊓ Z.moyPrasadPlus (T.coord (i+1)) 0,
    m ∉ positive D.i (T.normal i) ⊓ Z.moyPrasadPlus (T.coord i) 0 →
    seg (m • T.point i) (T.point i) ⊆ R →
    Switch (positive D.i (T.normal i) ⊓ Z.moyPrasadPlus (T.coord (i+1)) 0)
      (positive D.i (-(T.normal i)) ⊓ Z.moyPrasadPlus (T.coord i) 0) m

theorem geometry (matchStart : K (T.point 0) = K x)
    (seg : D.ReducedBuilding → D.ReducedBuilding → Set D.ReducedBuilding)
    (R : Set D.ReducedBuilding)
    (clear : ∀ i, T.ClearAt (Z := Z) seg R i) :
    (T.route A matchStart).Geometry seg R := by
  intro i
  change ∀ m ∈ positive D.i (T.normal i) ⊓ K (T.point (i+1)),
    m ∉ positive D.i (T.normal i) ⊓ K (T.point i) →
    seg (m • T.point i) (T.point i) ⊆ R →
    Switch (positive D.i (T.normal i) ⊓ K (T.point (i+1)))
      (positive D.i (-(T.normal i)) ⊓ K (T.point i)) m
  rw [point,point,A.strict,A.strict]
  exact clear i

end Trip
end Slice
end CuspidalInduction.RootMotion
