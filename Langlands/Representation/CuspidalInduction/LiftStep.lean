import Langlands.Representation.CuspidalInduction.LiftJoin
import Langlands.Representation.CuspidalInduction.LiftReindex
import Langlands.Representation.CuspidalInduction.ActualCutLaw

/-! Simultaneous incidence at the first germ in the cover. The
support is closed, so the original two endpoint extensions suffice. -/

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

theorem closed_segment (p : D.ReducedBuilding) {Z S : Set D.ReducedBuilding}
    {z : D.ReducedBuilding} :
    letI := h.metric
    IsClosed S → z ∈ closure Z → (∀ q ∈ Z, seg D p q ⊆ S) → seg D p z ⊆ S := by
  let _ := h.metric
  intro cl hz good y hy
  rw [seg_line h] at hy
  obtain ⟨t,ht,rfl⟩ := hy
  let f := fun a => line h p a t
  have lip : LipschitzWith 1 f := by
    apply LipschitzWith.of_dist_le_mul
    intro a c
    rw [NNReal.coe_one,one_mul]
    exact (contracting h p a c t ht).trans (mul_le_of_le_one_left dist_nonneg ht.2)
  have sub : Z ⊆ f ⁻¹' S := by
    intro a ha
    apply good a ha
    rw [seg_line h]
    exact ⟨t,ht,rfl⟩
  exact closure_minimal sub (cl.preimage lip.continuous) hz

def GoodSegment :
    letI := h.metric
    letI := MulAction.compHom D.ReducedBuilding q
    Stage (upstairs h ext j) π b past → ℝ≥0 → D.ReducedBuilding →
      D.ReducedBuilding → D.ReducedBuilding → Prop := by
  let _ := h.metric
  let _ := MulAction.compHom D.ReducedBuilding q
  exact fun A s x z y => ∀ i : A.cut.incident x, ∀ a : A.cut.incident z,
    (∀ p ∈ i.val.1.val, ∀ t ∈ a.val.1.val, seg D p t ⊆ Function.support A.P) →
    ∃ B : A.cut.ThroughLine s y i a, B.left.before ∈
      ((upstairs h ext j).grid b past).C.offers (A.cut.region (A.cut.top B.k.val))

theorem lifted_segments (hs : s < b) {x z : D.ReducedBuilding} (ne : x ≠ z)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    letI := h.metric
    letI := MulAction.compHom D.ReducedBuilding q
    ∀ A : Stage (upstairs h ext j) π b past, GoodSegment h ext j A s x z (line h x z t) := by
  let _ := h.metric
  let _ := MulAction.compHom D.ReducedBuilding q
  intro A i a supp
  obtain ⟨C,rc,mc⟩ := frame_of_offer h ext j i.val.2.val i.val.2.property
  obtain ⟨B,rb,mb⟩ := frame_of_offer h ext j a.val.2.val a.val.2.property
  have cz : seg D (C.chartAt C.a) z ⊆ Function.support A.P :=
    closed_segment h _ A.support_closed a.property
      (supp _ (rc ▸ (cell_inside _ _ : C.chartAt C.a ∈ C.region)))
  have bx : seg D (B.chartAt B.a) x ⊆ Function.support A.P := by
    apply closed_segment h _ A.support_closed i.property
    intro p hp _ hw
    have y : B.chartAt B.a ∈ a.val.1.val := rb ▸ (cell_inside _ _ : B.chartAt B.a ∈ B.region)
    exact supp p hp _ y ((portions h).reverse_mem hw)
  obtain ⟨R,hx,ep,dl⟩ := C.leg h (by simp) ne (S := Function.support A.P)
    (by rw [rc];exact i.val.1.property) cz (by rw [rc];exact i.property)
  obtain ⟨T,hz,eq,dr⟩ := B.leg h (by simp) ne.symm (S := Function.support A.P)
    (by rw [rb];exact a.val.1.property) bx (by rw [rb];exact a.property)
  obtain ⟨u,fx,mem,px,pz,rz,same⟩ := R.axes h T ne hx hz ep dl eq dr
  obtain ⟨e,he,eu⟩ := (Lifts.radical j ((C.shiftBy u).paired h r (-(R.left_axis u).v))).get mem
  subst u
  obtain ⟨k,rk,mk,mv,act⟩ := lifted_reindex h ext j C e s fx A i rc mc
  exact lifted_join h ext j (C.shiftBy (q e)) B (R.left_axis (q e)) T.right_axis hs px pz rz same
    e fx he t ht A i k a rk mk rb mb mv act

theorem lifted_step :
    letI := h.metric
    letI := MulAction.compHom D.ReducedBuilding q
    ∀ A : Stage (upstairs h ext j) π b past, A.StepData := by
  let _ := h.metric
  let _ := MulAction.compHom D.ReducedBuilding q
  intro A
  refine ⟨whole h (L := 0 :: b :: past) (by simp),?_,?_,?_,fun _ hs => lifted_passage h ext j hs A⟩
  · exact lifted_movable h ext j (M := 0 :: b :: past) (s := b) (fun _ ht => ht) (by simp) A
  · intro t _ _
    exact lifted_movable h ext j (M := 0 :: t :: b :: past) (s := t)
      (by intro x hx; simp only [List.mem_cons] at hx ⊢;exact hx.imp_right Or.inr) (by simp) A
  intro s hs
  apply first_germs h (L := 0 :: s :: b :: past) (by simp) (GoodSegment h ext j A s)
  intro x z ne
  exact Patch.small_pos.mono fun t ht =>
    lifted_segments h ext j hs ne (Set.Ioo_subset_Icc_self ht) A

end CuspidalInduction.RootMotion.Actual
