import Langlands.Representation.CuspidalInduction.AxisPassage

/-! Build the common line witness from two axes with the same
forward radical and the translated index. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise NNReal
namespace CuspidalInduction.RootMotion.Actual
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology Filter Topology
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

variable [IsTopologicalGroup (rationalPoints G)] [T2Space (rationalPoints G)] [TotallyDisconnectedSpace (rationalPoints G)]
    {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ (rationalPoints G) V}
     {b s : ℝ≥0} {past : List ℝ≥0}

theorem axes_join (C B : Frame D (0 :: b :: past)) (P : C.Axis) (R : B.Axis)
    (hs : s < b) {x z : D.ReducedBuilding} (hx : P.atTime 0 = x)
    (hz : P.atTime 1 = z) (hr : R.atTime 0 = z) (same : P.plus = R.plus)
    (u : rationalPoints G) (fx : u • x = x) (mem : u ∈ P.minus)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    letI := h.metric
    ∀ (E : Stage (geometry h) π b past) (i k : E.cut.incident x) (j : E.cut.incident z),
    C.region = k.val.1.val → C.model h b = k.val.2.val →
    B.region = j.val.1.val → B.model h b = j.val.2.val →
    (E.cut.pair x s i.val).Moves (E.cut.pair x s k.val) u →
    (∀ v, π u (E.cut.R (E.cut.top i.val) v) = E.cut.R (E.cut.top k.val) (π u v)) →
    ∃ W : E.cut.ThroughLine s (line h x z t) i j, W.left.before ∈
      ((geometry h).grid b past).C.offers (E.cut.region (E.cut.top W.k.val)) := by
  let _ := h.metric
  intro E i k j rc mc rb mb move act
  obtain ⟨S,old,pts,mid⟩ := axis_pass h C P hs x hx E k rc mc
  obtain ⟨T,_,_,_⟩ := axis_pass h B R hs z hr E j rb mb
  have right : E.cut.SmallerFlat s j P.plus R.minus := by rw [same]; exact T
  have ey := P.portion h t ht
  rw [hx,hz] at ey
  have y : line h x z t ∈ S.Z := by rw [pts,ey]; exact ⟨t,rfl⟩
  have endpt : z ∈ S.Z := by rw [pts]; exact ⟨1,hz⟩
  have norm : ∀ m ∈ S.J, MovesGroup m P.minus P.minus := by rw [mid]; exact P.norm h s
  have a := P.increasing h s zero_le_one
  have d := P.decreasing h s zero_le_one
  have c := P.increasing h s ht.2
  have e := P.decreasing h s ht.1
  rw [hx,hz] at a d
  rw [← ey,hz] at c
  rw [← ey,hx] at e
  have f : u⁻¹ • x = x := inv_smul_eq_iff.mpr fx.symm
  have m := P.minus.inv_mem mem
  let W : E.cut.ThroughLine s (line h x z t) i j :=
    ⟨P.plus,P.minus,R.minus,u⁻¹,f,m,k,S,right,y,a,c,d,e,norm,
      by rw [inv_inv]; exact move,by rw [inv_inv]; exact act,endpt⟩
  refine ⟨W,?_⟩
  change S.before ∈ ((geometry h).grid b past).C.offers k.val.1.val
  rw [old]
  exact ⟨C,rc,rfl⟩

end CuspidalInduction.RootMotion.Actual
