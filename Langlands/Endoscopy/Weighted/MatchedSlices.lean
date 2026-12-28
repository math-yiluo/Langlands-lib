import Langlands.Endoscopy.Weighted.RelativeComparison
import Langlands.Endoscopy.Weighted.RelativeSlice
import Langlands.Endoscopy.Weighted.OrbitalShifts
import Langlands.GroupScheme.InnerAutomorphismHom

/-! # Simultaneous original and auxiliary slices from matched specializations -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology MeasureTheory
open Langlands.GroupScheme Langlands.LocalField
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

namespace Langlands.Endoscopy.Weighted.Unramified
open RelativeBlock

universe u v w t e s
variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : Tests.{u,v}} {Y : Type s} [TopologicalSpace Y] {p : A.Index → Y}
  {R : Ordinary A} {O : OrbitalSpace A p}

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false

/-- One rational chart and one set of point integral formulas for an ordinary form. -/
structure SliceChart (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (R : Ordinary A) (O : OrbitalSpace A p) where
  top : OrbitalTopology R
  D : LeviSlices.{u,v,s,e} R O
  G : GroupScheme (Spec (CommRingCat.of F))
  [affine : IsAffineHom G.X.hom]
  [finite : LocallyOfFiniteType G.X.hom]
  [aff : IsAffine G.X.left]
  reductive : IsConnectedReductive G
  θ : G ≅ G
  outer : FiniteGeometricOuterOrder θ
  χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G
  points : RationalRadical R.space D.incl θ χ
  classes : ClassChart θ χ points.coord O.π
  cont : Continuous D.groupEquiv.symm
  unitary : ∀ g, ‖(O.ω g : ℂ)‖ = 1
  iwasawa : ∀ g : R.G, ∃ m ∈ D.M, ∃ n ∈ points.radical, ∃ k ∈ R.measure.K, g = m * n * k
  integrals : D.EquisingularIntegrals points classes

namespace SliceChart
attribute [local instance] affine finite aff
variable (B : SliceChart.{u,v,t,e,s} F R O)

/-- All classes use the same quotient measures and relative normalization. -/
def normalized : LeviSlices.{u,v,s,e} R O := B.D.relative B.classes.value

/-- A label map induced by multiplication by a Levi point central in the ambient group. -/
def Central (a : Y → Y) : Prop :=
  ∃ z : RationalPoint.levi B.χ, (B.G.innerIso z.val).hom = 𝟙 B.G ∧
    ∀ x, a (O.π x) = O.π (B.points.levi.symm (z * B.points.levi x))

theorem value_central {a : Y → Y} (ha : B.Central a) (y : Y) :
    B.classes.value (a y) = B.classes.value y := by
  obtain ⟨z, hz, he⟩ := ha
  obtain ⟨x, rfl⟩ := B.classes.quotient.surjective y
  rw [he, B.classes.value_apply, B.classes.value_apply]
  have h : B.points.coord (B.points.levi.symm (z * B.points.levi x)) = z.val * B.points.coord x := by
    rw [RationalRadical.coord, B.points.levi.apply_symm_apply]
    rfl
  rw [h]
  have heq : (adjointAt B.θ (z.val * B.points.coord x)).hom = (adjointAt B.θ (B.points.coord x)).hom := by
    rw [adjointAt, adjointAt, Iso.trans_hom, Iso.trans_hom, innerIso_mul_hom, hz, Category.comp_id]
  unfold relativeFunction adjointDifferential
  rw [heq]

/-- A comparison over the specified geometric field embedding. -/
def Matches {K : Type t} [Field K] {H : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom H.X.hom] (emb : F →+* K) (M : SubgroupFunctor H) (y : H ≅ H) (c : Y) : Prop :=
  letI := emb.toAlgebra
  B.classes.Matched M y c

theorem value_ne_zero {K : Type t} [Field K] [CharZero K]
    {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
    {emb : F →+* K} {M : SubgroupFunctor H} {y : H ≅ H} {c : Y}
    (hm : B.Matches emb M y c) (h : Equisingular M y) : B.classes.value c ≠ 0 := by
  let _ := emb.toAlgebra
  exact ClassChart.Matched.ne_zero B.classes hm h

theorem unit [CharZero F] [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]
    (c : Y) (hc : B.classes.value c ≠ 0) : B.normalized.UnitData.{u,v,t,e,t,s} F c ∧
      B.normalized.AtClass c := by
  let _ := B.top.t2
  let _ := B.top.lc
  let _ := B.top.topX
  let _ : T2Space R.X := (R.space.chartHomeomorph B.top.space R.point).t2Space
  exact B.D.relative_unit B.points B.classes B.reductive B.outer B.top.space B.cont B.unitary
    B.iwasawa B.integrals c hc

end SliceChart

variable {P : InducedRegular.{u,v,w,t,e,t} F} {H : InducedClasses.{u,v,w,t,e,t,s,t} P}
  {rows : ∀ n, AuxiliaryRows (P.aux n) H.q P.L.ambient}

/-- Match the original and each auxiliary form once per stable label,
before translating the auxiliary class by its center. -/
structure MatchedSlices (H : InducedClasses.{u,v,w,t,e,t,s,t} P)
    (rows : ∀ n, AuxiliaryRows (P.aux n) H.q P.L.ambient) where
  original : SliceChart.{u,v,t,e,s} F P.R H.ordinary
  levi : original.D.M = P.M
  originalMatch : ∀ c, original.Matches H.emb H.M (H.y c) (H.d c)
  aux : ∀ n, SliceChart.{u,v,t,e,s} F (P.aux n).ordinary (rows n).O
  auxMatch : ∀ n c, (aux n).Matches H.emb H.M (H.y c) ((rows n).d c)
  central : ∀ n h, (aux n).Central ((rows n).action h)

/-- Supply the slice field of `OrbitalShifts` with one normalized chart per node. -/
theorem MatchedSlices.slices [CharZero F] (B : MatchedSlices H rows) (c : H.C)
    (hc : Equisingular H.M (H.y c)) :
    (∃ D : LeviSlices.{u,v,s,e} P.R H.ordinary, D.M = P.M ∧ D.UnitData.{u,v,t,e,t,s} F (H.d c)) ∧
    ∀ n, ∃ D : LeviSlices.{u,v,s,e} (P.aux n).ordinary (rows n).O,
      ∀ h, D.UnitData.{u,v,t,e,t,s} F ((rows n).action h ((rows n).d c)) := by
  refine ⟨⟨B.original.normalized, B.levi,
    (B.original.unit _ (B.original.value_ne_zero (B.originalMatch c) hc)).1⟩, ?_⟩
  intro n
  refine ⟨(B.aux n).normalized, fun h => ((B.aux n).unit _ ?_).1⟩
  rw [(B.aux n).value_central (B.central n h)]
  exact (B.aux n).value_ne_zero (B.auxMatch n c) hc

end Langlands.Endoscopy.Weighted.Unramified
