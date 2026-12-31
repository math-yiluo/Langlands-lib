import Langlands.Representation.CuspidalInduction.LiftPassage
import Langlands.Representation.CuspidalInduction.JoinAxes

/-! The line with its actual common forward radical and the backward
transporter, lifted simultaneously. -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise NNReal ValuativeRel
namespace CuspidalInduction.RootMotion.Actual
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology Filter Topology
open CuspidalInduction.Cover
attribute [local instance] affineSource pointTopology
universe uk
variable {κ : Type uk} [Field κ]
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {D : ParahoricBuildingData G} (h : ChartData D)
open ValuationBuildingData AffineRootSystem
attribute [local instance] metricRootFintype RootTranslationMetric.normedAddCommGroup
  RootTranslationMetric.normedSpace RootTranslationMetric.innerProductSpace
  apartmentMetricSpace apartmentNormedAddTorsor RootTranslationMetric.finiteDimensional
open Langlands.GroupScheme.RealTorusSpace

universe v
variable {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] [TotallyDisconnectedSpace E]
    {q : E →* rationalPoints G} (ext : Extension q)
    {r : ℝ≥0} (j : SectionAt q (fun x => strict h x r))
    {V : Type (max v uk)} [AddCommGroup V] [Module κ V] {π : Representation κ E V}
    {b s : ℝ≥0} {past : List ℝ≥0}

theorem lifted_join (C B : Frame D (0 :: b :: past)) (P : C.Axis) (R : B.Axis)
    (hs : s < b) {x z : D.ReducedBuilding} (hx : P.atTime 0 = x)
    (hz : P.atTime 1 = z) (hr : R.atTime 0 = z) (same : P.plus = R.plus)
    (u : E) (fx : q u • x = x) (mem : u ∈ j.above (C.paired h r (-P.v)))
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    letI := h.metric
    letI := MulAction.compHom D.ReducedBuilding q
    ∀ (A : Stage (upstairs h ext j) π b past) (i k : A.cut.incident x) (a : A.cut.incident z),
    C.region = k.val.1.val → FlatLift j (r ≤ b) (C.model h b) k.val.2.val →
    B.region = a.val.1.val → FlatLift j (r ≤ b) (B.model h b) a.val.2.val →
    (A.cut.pair x s i.val).Moves (A.cut.pair x s k.val) u →
    (∀ v, π u (A.cut.R (A.cut.top i.val) v) = A.cut.R (A.cut.top k.val) (π u v)) →
    ∃ W : A.cut.ThroughLine s (line h x z t) i a, W.left.before ∈
      ((upstairs h ext j).grid b past).C.offers (A.cut.region (A.cut.top W.k.val)) := by
  let _ := h.metric
  let _ := MulAction.compHom D.ReducedBuilding q
  intro A i k a rc mc rb mb move act
  obtain ⟨S,old,pts,mid⟩ := lifted_axis h ext j C P hs hx A k rc mc
  obtain ⟨T,_,_,_⟩ := lifted_axis h ext j B R hs hr A a rb mb
  let plus := Lifts.radical j (C.paired h r P.v)
  let minus := Lifts.radical j (C.paired h r (-P.v))
  have e := plus.eq (Lifts.radical j (B.paired h r R.v)) same
  have right : A.cut.SmallerFlat s a (j.above (C.paired h r P.v)) (j.above (B.paired h r (-R.v))) :=
    by rw [e]; exact T
  have ey := P.portion h t ht
  rw [hx,hz] at ey
  have y : line h x z t ∈ S.Z := by rw [pts,ey]; exact ⟨t,rfl⟩
  have endpt : z ∈ S.Z := by rw [pts];exact ⟨1,hz⟩
  have p := P.increasing h s zero_le_one
  have d := P.decreasing h s zero_le_one
  have c := P.increasing h s ht.2
  have n := P.decreasing h s ht.1
  rw [hx,hz] at p d
  rw [← ey,hz] at c
  rw [← ey,hx] at n
  have f : u⁻¹ • x = x := inv_smul_eq_iff.mpr (show u • x = x from fx).symm
  let m := (j.above (C.paired h r (-P.v))).inv_mem mem
  have kx := strict_lift h ext j x s
  have kz := strict_lift h ext j z s
  have ky := strict_lift h ext j (line h x z t) s
  let W : A.cut.ThroughLine s (line h x z t) i a :=
    ⟨_,_,_,u⁻¹,f,m,k,S,right,y,
      (plus.inter kx).mono (plus.inter kz) p,(plus.inter ky).mono (plus.inter kz) c,
      (minus.inter kz).mono (minus.inter kx) d,(minus.inter ky).mono (minus.inter kx) n,
      fun l hl => minus.move minus (stable_strict h r) (P.norm h s _ (mid.proj hl)),
      by rw [inv_inv];exact move,by rw [inv_inv];exact act,endpt⟩
  refine ⟨W,?_⟩
  change S.before ∈ ((upstairs h ext j).grid b past).C.offers k.val.1.val
  rw [old]
  exact k.val.2.property

end CuspidalInduction.RootMotion.Actual
