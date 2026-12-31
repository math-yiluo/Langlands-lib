import Langlands.Representation.CuspidalInduction.FrameReach

/-! Supply all flats on depth cells, then assemble the nested family
of grids indexed by the current depth and the list of retained cuts. -/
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
attribute [local instance] metricRootFintype RootTranslationMetric.normedAddCommGroup
  RootTranslationMetric.normedSpace RootTranslationMetric.innerProductSpace
  apartmentMetricSpace apartmentNormedAddTorsor RootTranslationMetric.finiteDimensional

open Langlands.GroupScheme.RealTorusSpace
variable {L : List ℝ≥0}
namespace Frame
variable (C B : Frame D L)

def shiftBy (k : rationalPoints G) : Frame D L :=
  ⟨k*C.g,C.a,C.v,C.general⟩

theorem shift_region (k : rationalPoints G) :
    (C.shiftBy k).region = k • C.region := by
  change cell D L ((k*C.g) • D.apartmentMap C.a) = k • cell D L (C.chartAt C.a)
  rw [cell_image,mul_smul]
  rfl

theorem shift_subgroup (k : rationalPoints G) (H : Subgroup (rationalPoints G)) :
    MovesGroup k (C.subgroup H) ((C.shiftBy k).subgroup H) := by
  have m := ((C.shiftBy k).move H).mul (C.move H).inv
  change MovesGroup (k * C.g * C.g⁻¹) _ _ at m
  rwa [mul_inv_cancel_right] at m
end Frame

def cover (r : ℝ≥0) {L : List ℝ≥0} (hz : 0 ∈ L) :
    FlatCover (fun z => strict h z r) where
  offers c := {F | ∃ C : Frame D L, C.region = c ∧ C.model h r = F}
  contains := by
    rintro _ _ ⟨C,rfl,rfl⟩
    exact C.contains h hz
  align := by
    rintro _ _ ⟨C,rfl,rfl⟩ _ ⟨B,e,rfl⟩ x hx
    exact C.reach h B hz r e.symm x hx

def grid (r : ℝ≥0) {L : List ℝ≥0}
    (hz : 0 ∈ L) (hr : r ∈ L) :
    letI := h.metric
    Grid (rationalPoints G) D.ReducedBuilding (fun z => strict h z r) := by
  let _ := h.metric
  exact {
    A := strata h hz
    C := cover h r hz
    constant := fun _ _ hy => (cell_const h hr hy).2
    rank := grade_action h hz
    cells := cell_action L
    cover := by
      intro x _
      obtain ⟨g,a,rfl⟩ := D.exists_smul_apartmentMap x
      obtain ⟨v,hv⟩ := exists_general D (vectorSpan ℝ (facet (cuts D L) a))
      let C : Frame D L := ⟨g,a,v,hv⟩
      exact ⟨C.model h r,C,rfl,rfl⟩
    moves := by
      rintro k x _ ⟨C,e,rfl⟩
      refine ⟨(C.shiftBy k).model h r,⟨C.shiftBy k,?_,rfl⟩,
        C.shift_subgroup k _,C.shift_subgroup k _⟩
      change C.region = cell D L x at e
      rw [C.shift_region,e,cell_image]
      rfl }

structure Subdivisions (h : ChartData D) [TopologicalSpace D.ReducedBuilding] where
  grid : ∀ b : ℝ≥0, List ℝ≥0 →
    Grid (rationalPoints G) D.ReducedBuilding (fun x => strict h x b)
  refines : ∀ b l s, s < b → (grid b l).A.Refined (grid s (b :: l)).A

def divisions :
    letI := h.metric
    Subdivisions h := by
  let _ := h.metric
  exact {
    grid := fun b l => grid h b (L := 0 :: b :: l) (by simp) (by simp)
    refines := by
      intro b l s _
      apply subdivide h (L := 0 :: b :: l) (M := 0 :: s :: b :: l) (by simp) (by simp)
      intro r hr
      simp only [List.mem_cons] at hr ⊢
      exact hr.imp_right Or.inr }

def geometry :
    letI := h.metric
    Geometry (rationalPoints G) D.ReducedBuilding := by
  let _ := h.metric
  exact {
    K := strict h
    J := weak h
    compact := h.level.compact
    isOpen := h.level.isOpen
    fixes := h.level.fixes
    conj := conjugate h
    weak := h.level.weak
    strict := h.level.strict
    left := h.level.left
    basis := h.level.basis
    nearby := h.level.nearby
    across := h.level.across
    alcove := h.level.alcove
    closed := h.level.closed
    meets := h.level.meets
    seg := seg D
    arcs := arcs h
    singleton := singleton h
    along := fun s x z _ y hy => along_actual h s x z y hy
    grid := (divisions h).grid
    refines := (divisions h).refines }

end CuspidalInduction.RootMotion.Actual
