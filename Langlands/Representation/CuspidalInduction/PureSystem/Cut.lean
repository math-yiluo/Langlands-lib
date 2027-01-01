import Langlands.Representation.CuspidalInduction.PureSystem.OrderedTest
import Langlands.Representation.CuspidalInduction.WholeFaces

/-! Evaluating the selection at a prescribed grade in any smooth representation. -/
noncomputable section
namespace CuspidalInduction.LocalCenter
open Langlands CategoryTheory Langlands.Compact Langlands.Parahoric.Coefficients Langlands.SmoothRep
open scoped NNReal
universe u v uk
variable {κ : Type uk} [Field κ] {G : Type u} [Group G] [TopologicalSpace G]
  {T : Type v} [TopologicalSpace T] [MulAction G T]
  {D : Geometry G T} {b s : ℝ≥0} {l : List ℝ≥0}

structure GradeOffer (D : Geometry G T) (b : ℝ≥0) (l : List ℝ≥0) (n : ℕ) where
  y : T
  grade : (D.grid b l).A.grade y = n
  plane : Model D b
  offered : plane ∈ (D.grid b l).C.offers ((D.grid b l).A.cell y)

namespace System
variable [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
  {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
  (e : System D κ b l) (uK : D.InvertibleLevels κ) (smooth : IsSmooth π) (n : ℕ)

/-- Use all offers of the chosen old grade, including those with zero evaluated stalk. -/
def cutAtGrade : CutStep π T (Set.range (D.grid b l).A.cell) (GradeOffer D b l n) b where
  smooth := smooth
  K := D.K
  units := uK
  compact := D.compact
  fixes := D.fixes
  conjugate := D.conj
  anti := D.antitone
  nearby := D.nearby
  across := D.across
  old := e.onRestriction uK smooth
  equiv := e.equivariant smooth uK
  central := e.onRestriction_central smooth uK
  region c := c.val
  finite := (D.grid b l).A.finite
  top i := ⟨_,i.y,rfl⟩
  R c := e.onRestriction uK smooth c.property.choose
  constant c x h := e.onRestriction_constant smooth uK (by rw [c.property.choose_spec]; exact h)
  face c x h v := by
    have i : (D.grid b l).A.face x c.property.choose := by
      unfold Strata.face
      rw [c.property.choose_spec]
      exact h
    exact (e.onRestriction_central smooth uK x).fixes (e.face_range smooth uK i ⟨v,rfl⟩)
  U i := i.plane.U
  Q i := i.plane.Q
  move g i := by
    obtain ⟨B,hB,u,q⟩ := (D.grid b l).moves g i.y i.plane i.offered
    exact ⟨⟨g • i.y,((D.grid b l).rank g i.y).trans i.grade,B,hB⟩,
      (D.grid b l).cells g i.y,u,q⟩

theorem evaluate (planes : PlaneFacts D) (hs : s < b) (x : T) :
    (e.pureAt hs n x).onRestriction (uK x s) smooth = (e.cutAtGrade uK smooth n).purified hs x := by
  let A := e.cutAtGrade uK smooth n
  apply ProjectorComparison.uniqueEvaluation A hs x _
    ((e.pureAt hs n x).central (uK x s) (Factors.restricted _ smooth))
  intro M hm
  change Subrepresentation (π.comp (D.K x s).subtype) at M
  have eq (a : GradeOffer D b l n) : e.onRestriction uK smooth a.y = A.R (A.top a) :=
    A.constant _ _ ((D.grid b l).A.inside a.y)
  rw [← (e.pureAt hs n x).atom_iff smooth (uK x s) M hm]
  constructor
  · rintro ⟨y,g,i,k,F,hF,p⟩
    let a : GradeOffer D b l n := ⟨y,g,F,hF⟩
    refine ⟨⟨a,i⟩,?_⟩
    change (∀ v ∈ M, A.R (A.top a) v = v) ∧ (A.pair x s a).survives M.toSubmodule
    rw [← eq a]
    exact (e.ordered_test uK smooth M hm planes hs i hF (A.pair x s a) rfl rfl rfl).mp ⟨k,p⟩
  rintro ⟨⟨a,i⟩,k,p⟩
  change ∀ v ∈ M, A.R (A.top a) v = v at k
  rw [← eq a] at k
  obtain ⟨sel,pure⟩ := (e.ordered_test uK smooth M hm planes hs i a.offered
    (A.pair x s a) rfl rfl rfl).mpr ⟨k,p⟩
  exact ⟨a.y,a.grade,i,sel,a.plane,a.offered,pure⟩

theorem evaluated_image (planes : PlaneFacts D) (hs : s < b) (x : T) :
    let A := e.cutAtGrade uK smooth n
    ((e.pureAt hs n x).onRestriction (uK x s) smooth).range =
      ⨆ i : A.incident x, (A.R (A.top i.val)).range ⊓ (A.pair x s i.val).space := by
  rw [e.evaluate uK smooth n planes hs]
  exact ProjectorComparison.evaluatedSum _ _ _

theorem grade_incident (whole : (D.grid b l).A.WholeFaces) {x t : T}
    (h : t ∈ (D.grid b l).A.cell x) :
    (e.cutAtGrade uK smooth n).incident t = (e.cutAtGrade uK smooth n).incident x := by
  ext a
  change t ∈ closure ((D.grid b l).A.cell a.y) ↔ x ∈ closure ((D.grid b l).A.cell a.y)
  constructor
  · exact fun ht => whole _ _ ht (by rw [(D.grid b l).A.same h]; exact (D.grid b l).A.inside _)
  exact fun hx => whole _ _ hx h

theorem evaluated_face [ContinuousConstSMul G T] (planes : PlaneFacts D)
    (whole : (D.grid b l).A.WholeFaces) (hs : s < b) {x y : T}
    (i : (D.grid s (b :: l)).A.face x y) (v : V) :
    let P := fun z => (e.pureAt hs n z).onRestriction (uK z s) smooth
    P x (P y v) = P y v ∧ P y (P x v) = P y v := by
  dsimp only
  rw [e.evaluate uK smooth n planes hs,e.evaluate uK smooth n planes hs]
  exact (e.cutAtGrade uK smooth n).face_new hs i (fun t ht =>
    ⟨(D.grid s (b :: l)).constant y t ht,
     e.grade_incident uK smooth n whole ((D.refines b l s hs).carrier y ht)⟩) v

/-- At the top of the evaluated support one may use the smaller index of the
canonical cut, which drops old cells with zero action. -/
theorem evaluate_top (planes : PlaneFacts D) (hs : s < b) (F : Stage D π b l)
    (old : ∀ y, F.P y = e.onRestriction F.units F.smooth y) (x : T) :
    (e.pureAt hs F.dim x).onRestriction (F.units x s) F.smooth = F.cut.purified hs x := by
  apply ProjectorComparison.uniqueEvaluation F.cut hs x _
    ((e.pureAt hs F.dim x).central (F.units x s) (Factors.restricted _ F.smooth))
  intro M hm
  change Subrepresentation (π.comp (D.K x s).subtype) at M
  rw [← (e.pureAt hs F.dim x).atom_iff F.smooth (F.units x s) M hm]
  constructor
  · rintro ⟨y,g,i,k,B,hB,p⟩
    have nz : F.P y ≠ 0 := by
      rw [old]
      intro zero
      have sub := ((e.atPoint y).up_atom_iff F.smooth (F.units y b) M
        (fixed_in_cell D hs i).choose_spec.2.1 (e.incident_central F.smooth F.units i hs) hm).mp k
      apply hm.1
      apply bot_unique
      intro v hv
      obtain ⟨w,hw⟩ := sub hv
      exact (Submodule.mem_bot κ).mpr (hw.symm.trans (LinearMap.congr_fun zero w))
    let c : F.top := ⟨_,y,nz,g,rfl⟩
    let a : F.Index := ⟨c,B,hB⟩
    refine ⟨⟨a,i⟩,?_⟩
    change (∀ v ∈ M, F.cut.R c v = v) ∧ (F.cut.pair x s a).survives M.toSubmodule
    have eq : F.P y = F.cut.R c := F.cut.constant c y ((D.grid b l).A.inside y)
    rw [← eq,old]
    exact (e.ordered_test F.units F.smooth M hm planes hs i hB
      (F.cut.pair x s a) rfl rfl rfl).mp ⟨k,p⟩
  rintro ⟨⟨⟨c,B,hB⟩,i⟩,k,p⟩
  obtain ⟨_,g,hc⟩ := F.base_spec c
  have j : (D.grid b l).A.face x (F.base c) := by
    unfold Strata.face
    rw [hc]
    exact i
  have offer : B ∈ (D.grid b l).C.offers ((D.grid b l).A.cell (F.base c)) := by
    rw [hc]
    exact hB
  change ∀ v ∈ M, F.P (F.base c) v = v at k
  rw [old] at k
  obtain ⟨sel,pure⟩ := (e.ordered_test F.units F.smooth M hm planes hs j offer
    (F.cut.pair x s ⟨c,B,hB⟩) rfl rfl rfl).mpr ⟨k,p⟩
  exact ⟨_,g,j,sel,B,offer,pure⟩

theorem evaluated_top_image (planes : PlaneFacts D) (hs : s < b) (F : Stage D π b l)
    (old : ∀ y, F.P y = e.onRestriction F.units F.smooth y) (x : T) :
    ((e.pureAt hs F.dim x).onRestriction (F.units x s) F.smooth).range =
      ⨆ i : F.cut.incident x, (F.cut.R (F.cut.top i.val)).range ⊓ (F.cut.pair x s i.val).space := by
  rw [e.evaluate_top planes hs F old]
  exact ProjectorComparison.evaluatedSum _ _ _

end System
end CuspidalInduction.LocalCenter
