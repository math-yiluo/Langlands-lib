import Langlands.Endoscopy.SimultaneousTransfer.RegularSections
import Langlands.Endoscopy.SimultaneousTransfer.SourcePatching
import Langlands.HarmonicAnalysis.SchwartzBruhatBoxDecomposition

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer.LocalFamily.ClassChart

open Langlands.GroupScheme HarmonicAnalysis
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u w z
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {Z : LocalFamily.{u,w} F}
  {T : Type z} [TopologicalSpace T] (C : Z.ClassChart T)
  (U : Set (rationalPoints Z.X.G))

/-- Source cutoff preserving an assigned support condition. -/
def cutSupported {V : Set T} (h : IsClopen V) (x : SchwartzBruhat.supportedIn U) :
    SchwartzBruhat.supportedIn U := by
  refine ⟨(C.pull h).cut x.val, fun g hg => x.property g ?_⟩
  intro he
  apply hg
  change (C.pull h).carrier.indicator x.val g = 0
  by_cases hm : g ∈ (C.pull h).carrier
  · exact (Set.indicator_of_mem hm _).trans he
  · exact Set.indicator_of_notMem hm _

/-- A compact bound on the nonzero rows carrying local regular sections. -/
def regularSupport (laws : DescentLaws.{u}) (y : (Z.diagram laws).Elliptic) : Prop :=
  ∃ K : Set T, IsCompact K ∧
    (∀ j : Z.RowIndex, (Z.diagram laws).regularEval (Z.rows laws) j y ≠ 0 → C.value laws j ∈ K) ∧
    ∀ a ∈ K, Nonempty (RegularSections laws C a U)

variable [T2Space T] [ZeroDimensionalSpace T]
  (R : RowLaws.{u}) (I : RegularLaws.{u}) (compat : Z.Compatible) (top : Z.TopExists)

include I compat in
theorem regularLift (ho : IsOpen U) (y : (Z.diagram R.toDescentLaws).Elliptic)
    (hy : Z.topFixed R.toDescentLaws y) (hs : C.regularSupport U R.toDescentLaws y) :
    ∃ f : SchwartzBruhat (rationalPoints Z.X.G), Function.support f ⊆ U ∧
      Z.transfer R.toDescentLaws top (Z.X.tests.classOf f) = y := by
  let D := Z.diagram R.toDescentLaws
  let m := Z.rows R.toDescentLaws
  let label : Z.RowIndex → T := C.value R.toDescentLaws
  let ev := fun j : Z.RowIndex => (D.regularRow m j).comp (SchwartzBruhat.supportedIn U).subtype
  let b := fun j : Z.RowIndex => D.regularEval m j y
  have tr (j : Z.RowIndex) (f : SchwartzBruhat (rationalPoints Z.X.G)) :
      D.regularEval m j (Z.transfer R.toDescentLaws top (Z.X.tests.classOf f)) = D.regularRow m j f :=
    Z.transfers R.toDescentLaws top j.1 f j.2
  obtain ⟨K, hc, supp, sect⟩ := hs
  suffices h : ∃ f : SchwartzBruhat.supportedIn U, ∀ j, ev j f = b j by
    obtain ⟨f, hf⟩ := h
    refine ⟨f.val, fun g hg => f.property g hg, ?_⟩
    funext e
    apply (Z.determination R.toDescentLaws e).eq_of_eval_eq
    exact fun p => (tr ⟨e, p⟩ f.val).trans (hf ⟨e, p⟩)
  refine glueEvaluations label ev (fun h => C.cutSupported U h)
    (fun h x j _ => C.row_pull R.toDescentLaws h j x.val) b ⟨K, hc, supp⟩ ?_
  intro a
  by_cases ha : a ∈ K
  · obtain ⟨P⟩ := sect a ha
    obtain ⟨f, hf, val⟩ := P.block.prescribe I U ho P.inside (fun j => b j.val)
    have hagree := P.agree _ y (Z.transfer_fixed R compat top (Z.X.tests.classOf f)) hy
      (fun j => (tr j.val f).trans (val j))
    obtain ⟨V, hv, hopen, hav⟩ := mem_nhds_iff.mp hagree
    refine ⟨V, hav, hopen, ⟨f, fun g hg => hf hg⟩, fun j hj => ?_⟩
    exact (tr j f).symm.trans (hv hj j rfl)
  · refine ⟨Kᶜ, ha, hc.isClosed.isOpen_compl, 0, fun j hj => ?_⟩
    rw [map_zero]
    exact (not_ne_iff.mp (mt (supp j) hj)).symm

include I compat in
theorem regularTransfer (ho : IsOpen U) (source : Submodule ℂ Z.X.tests.Q)
    (inside : ∀ f : SchwartzBruhat (rationalPoints Z.X.G), Function.support f ⊆ U →
      Z.X.tests.classOf f ∈ source)
    (elliptic : Submodule ℂ (Z.diagram R.toDescentLaws).Elliptic)
    (fixed : ∀ y ∈ elliptic, Z.topFixed R.toDescentLaws y)
    (support : ∀ y ∈ elliptic, C.regularSupport U R.toDescentLaws y) :
    ∀ y ∈ elliptic, ∃ x : source, Z.transfer R.toDescentLaws top x.val = y := by
  intro y hy
  obtain ⟨f, hf, eq⟩ := C.regularLift U R I compat top ho y (fixed y hy) (support y hy)
  exact ⟨⟨Z.X.tests.classOf f, inside f hf⟩, eq⟩

end Langlands.Endoscopy.SimultaneousTransfer.LocalFamily.ClassChart
