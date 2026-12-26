import Langlands.Endoscopy.SimultaneousTransfer.BranchCover
import Langlands.Endoscopy.SimultaneousTransfer.RelativeInterpolation

/-! # Supported inverse matching from labeled fibers and local branches -/
noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer.LocalFamily.ClassChart
open Langlands.GroupScheme HarmonicAnalysis
open scoped PointInstances

universe u w z
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 80000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {Z : LocalFamily.{u,w} F}
  {T : Type z} [TopologicalSpace T] (C : Z.ClassChart T)
  (U : Set (rationalPoints Z.X.G)) (a : T)

/-- A common anchor and separated relative labels for the orbits over `a`,
with the anchor representatives in the prescribed source domain. -/
def labeledIn : Prop :=
  ∃ (p : Regular Z.X.α) (b : Z.RowAt p), C.source p.val = a ∧ C.OrbitLabels b ∧
    ∀ i : ↥(Z.representatives b.index).reps, i.val.val ∈ U

variable {C U a} (laws : DescentLaws.{u}) (compat : Z.Compatible)
  (y : (Z.diagram laws).Elliptic) (hy : Z.topFixed laws y)

theorem labeledIn.restrict (h : C.labeledIn U a) {V : Set T} (ha : a ∈ V) :
    C.labeledIn (U ∩ C.source ⁻¹' V) a := by
  obtain ⟨p, b, hp, hb, hu⟩ := h
  refine ⟨p, b, hp, hb, fun i => ⟨hu i, ?_⟩⟩
  have hi := (C.matching _ _ i.val ((Z.representatives b.index).classes.mem i)).1
  change C.source i.val.val ∈ V
  rwa [hi, ← (C.matching _ _ p b.mem).1, hp]

include compat hy in
theorem labeledIn.solve (h : C.labeledIn U a) (ho : IsOpen U) :
    ∃ f : SchwartzBruhat (rationalPoints Z.X.G), Function.support f ⊆ U ∧
      ∀ j, C.value laws j = a → Z.rowEquation laws f y j := by
  obtain ⟨p, b, rfl, hb, hu⟩ := h
  let S := Z.rationalClasses p
  have := (Z.X.D.model p).finite_full
  have : NeZero (Monoid.exponent ↥S) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨e⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity ↥S ℂ
  have : Finite ↥(C.rowOrbits (C.source p.val)) :=
    Finite.of_injective (e ∘ hb.character) (e.injective.comp hb.injective)
  choose rows orbit rel using hb.spec
  let v := fun o => (Z.diagram laws).regularEval (Z.rows laws) (rows o).index y
  obtain ⟨f, hf, values⟩ := b.interpolate rows hb.character hb.injective rel U ho hu v
  refine ⟨f, hf, fun j hj => ?_⟩
  let o : ↥(C.rowOrbits (C.source p.val)) := ⟨Z.rowOrbit j, j, hj, rfl⟩
  exact equation_of_orbit laws compat (k := j) (orbit o) f y hy (values o)

include compat hy in
theorem labeledIn.near (h : C.labeledIn U a) (ho : IsOpen U)
    (branches : ∀ e, Nonempty (C.BranchCover a e)) :
    ∃ f : SchwartzBruhat (rationalPoints Z.X.G), Function.support f ⊆ U ∧
      ∀ᶠ t in 𝓝 a, ∀ j, C.value laws j = t → Z.rowEquation laws f y j := by
  obtain ⟨f, hf, center⟩ := h.solve laws compat y hy ho
  exact ⟨f, hf, propagate laws compat f y hy branches center⟩

variable [T2Space T] [ZeroDimensionalSpace T]
  (branches : ∀ a ∈ closure (C.rowSupport laws y), ∀ e, Nonempty (C.BranchCover a e))
  (labels : ∀ a ∈ C.rowSupport laws y, C.labeledIn U a)

include compat hy branches labels in
/-- Solve all matching equations in an arbitrary parameter neighborhood of
the nonzero rows, without assuming forward realization. -/
theorem branchLift (ho : IsOpen U) {V : Set T} (hv : IsOpen V)
    (inside : C.rowSupport laws y ⊆ V) :
    ∃ f : SchwartzBruhat (rationalPoints Z.X.G), Function.support f ⊆ U ∩ C.source ⁻¹' V ∧
      ∀ j, Z.rowEquation laws f y j := by
  let A := U ∩ C.source ⁻¹' V
  let D := Z.diagram laws
  let m := Z.rows laws
  let ev := fun j : Z.RowIndex => (D.regularRow m j).comp (SchwartzBruhat.supportedIn A).subtype
  let b := fun j : Z.RowIndex => D.regularEval m j y
  let K := closure (C.rowSupport laws y)
  have supp (j : Z.RowIndex) (ne : b j ≠ 0) : C.value laws j ∈ K :=
    subset_closure ⟨j, rfl, ne⟩
  suffices h : ∃ f : SchwartzBruhat.supportedIn A, ∀ j, ev j f = b j by
    obtain ⟨f, hf⟩ := h
    exact ⟨f.val, fun x hx => f.property x hx, hf⟩
  refine glueEvaluations (C.value laws) ev (fun h => C.cutSupported A h)
    (fun h x j _ => C.row_pull laws h j x.val) b
    ⟨K, C.compact_closure_rowSupport laws y, supp⟩ ?_
  intro a
  by_cases ha : a ∈ K
  · have br := branches a ha
    have hm := rowSupport_of_branches laws compat y hy br ha
    have site := (labels a hm).restrict (inside hm)
    obtain ⟨f, hf, h⟩ := site.near laws compat y hy (ho.inter (hv.preimage C.continuous)) br
    obtain ⟨W, hw, hopen, haw⟩ := mem_nhds_iff.mp h
    exact ⟨W, haw, hopen, ⟨f, fun x hx => hf hx⟩, fun j hj => hw hj j rfl⟩
  · refine ⟨Kᶜ, ha, isClosed_closure.isOpen_compl, 0, fun j hj => ?_⟩
    rw [map_zero]
    exact (not_ne_iff.mp (mt (supp j) hj)).symm

include compat hy branches labels in
theorem branchLift_cuspidal (ho : IsOpen U)
    (avoid : ∀ p (q : (Z.sourceLevi p).L.regular) (g : rationalPoints Z.X.G),
      (rationalTwist Z.X.α).conj g ((Z.sourceLevi p).L.ambient q).val ∉ U)
    {V : Set T} (hv : IsOpen V) (inside : C.rowSupport laws y ⊆ V) :
    ∃ f : SchwartzBruhat (rationalPoints Z.X.G), Function.support f ⊆ U ∩ C.source ⁻¹' V ∧
      Z.X.tests.classOf f ∈ (Z.diagram laws).cuspidal ∧ ∀ j, Z.rowEquation laws f y j := by
  obtain ⟨f, hf, eq⟩ := branchLift laws compat y hy branches labels ho hv inside
  let P : RegularRegion C laws :=
    ⟨U, U, Set.Subset.rfl, ho, avoid, ∅, fun _ h => False.elim h⟩
  exact ⟨f, hf, P.cusp (P.of_regular f (hf.trans Set.inter_subset_left)), eq⟩

end Langlands.Endoscopy.SimultaneousTransfer.LocalFamily.ClassChart
