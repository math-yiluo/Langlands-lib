import Langlands.Endoscopy.SimultaneousTransfer.RegularFiber

/-! # Regular lifting from the nonzero target fibers -/
noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer.LocalFamily.ClassChart
open Langlands.GroupScheme HarmonicAnalysis
open scoped PointInstances

universe u w z
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {Z : LocalFamily.{u,w} F}
  {T : Type z} [TopologicalSpace T] (C : Z.ClassChart T)
  (laws : DescentLaws.{u}) (y : (Z.diagram laws).Elliptic)

/-- Parameters with at least one nonzero evaluation on a strong matching row. -/
def rowSupport : Set T :=
  {a | ∃ j : Z.RowIndex, C.value laws j = a ∧
    (Z.diagram laws).regularEval (Z.rows laws) j y ≠ 0}

/-- Each downstairs point at the parameter lifts to a strong target row. -/
def strongLifts (a : T) : Prop :=
  ∀ e z, C.target e z = a → ∃ q : (Z.main e).N.rows (Z.upper e).E,
    (Z.upper e).E.project q.val.val = z

variable [T2Space T]

theorem compact_closure_rowSupport : IsCompact (closure (C.rowSupport laws y)) := by
  choose K _ hc meets using fun e => (Z.upper e).compact_active (y e)
  have hk : IsCompact (⋃ e, C.target e '' K e) :=
    isCompact_iUnion fun e => (hc e).image (C.continuousTarget e)
  apply hk.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hk.isClosed
  rintro _ ⟨⟨e, p⟩, rfl, ne⟩
  obtain ⟨q, hq, x, hx⟩ := meets e p.val ne
  exact Set.mem_iUnion.mpr ⟨e, _, hx, C.stable e p.val q hq x⟩

/-- Zero evaluations propagate to a neighborhood if the entire target fiber
has strong lifts. The stable support bound also handles empty fibers. -/
theorem mem_rowSupport_of_lifts {a : T} (ha : a ∈ closure (C.rowSupport laws y))
    (lift : C.strongLifts a) : a ∈ C.rowSupport laws y := by
  by_contra hn
  have near (e : Z.Ell) : ∀ᶠ t in 𝓝 a, ∀ p : Regular (Z.upper e).φ,
      C.target e ((Z.upper e).E.project p.val) = t → (Z.upper e).tests.eval p (y e) = 0 := by
    apply (Z.upper e).zero_near (y e) (C.parameters e).target a
    intro z hz
    obtain ⟨p, hp⟩ := lift e z hz
    exact ⟨p.val, hp, not_ne_iff.mp fun ne => hn
      ⟨⟨e, p⟩, (congrArg (C.target e) hp).trans hz, ne⟩⟩
  have h : (C.rowSupport laws y)ᶜ ∈ 𝓝 a := by
    filter_upwards [eventually_all.mpr near] with t ht
    rintro ⟨⟨e, p⟩, he, ne⟩
    exact ne (ht e p.val he)
  exact (mem_closure_iff_frequently.mp ha) h

theorem compact_rowSupport (lift : ∀ a ∈ closure (C.rowSupport laws y), C.strongLifts a) :
    IsCompact (C.rowSupport laws y) := by
  have he : closure (C.rowSupport laws y) = C.rowSupport laws y :=
    Set.Subset.antisymm (fun _ ha => C.mem_rowSupport_of_lifts laws y ha (lift _ ha)) subset_closure
  exact he ▸ C.compact_closure_rowSupport laws y

variable [ZeroDimensionalSpace T] (R : RowLaws.{u}) (compat : Z.Compatible) (top : Z.TopExists)

include compat in
/-- Interpolate only on contributing fibers. The surrounding rows are
controlled by stable vanishing, and all source representatives stay in `U`. -/
theorem fiberLift (U : Set (rationalPoints Z.X.G)) (ho : IsOpen U)
    (y : (Z.diagram R.toDescentLaws).Elliptic) (hy : Z.topFixed R.toDescentLaws y)
    (hc : IsCompact (C.rowSupport R.toDescentLaws y))
    (data : ∀ a ∈ C.rowSupport R.toDescentLaws y, ∃ S : C.RegularFiber a,
      ∀ i : ↥(Z.representatives S.block.base).reps, i.val.val ∈ U)
    {V : Set T} (hv : IsOpen V) (hsupp : C.rowSupport R.toDescentLaws y ⊆ V) :
    ∃ f : SchwartzBruhat (rationalPoints Z.X.G), Function.support f ⊆ U ∩ C.source ⁻¹' V ∧
      Z.transfer R.toDescentLaws top (Z.X.tests.classOf f) = y := by
  let D := Z.diagram R.toDescentLaws
  let m := Z.rows R.toDescentLaws
  let A := U ∩ C.source ⁻¹' V
  let ev := fun j : Z.RowIndex => (D.regularRow m j).comp (SchwartzBruhat.supportedIn A).subtype
  let b := fun j : Z.RowIndex => D.regularEval m j y
  have tr (j : Z.RowIndex) (f : SchwartzBruhat (rationalPoints Z.X.G)) :
      D.regularEval m j (Z.transfer R.toDescentLaws top (Z.X.tests.classOf f)) = D.regularRow m j f :=
    Z.transfers R.toDescentLaws top j.1 f j.2
  let K := C.rowSupport R.toDescentLaws y
  have supp (j : Z.RowIndex) (ne : b j ≠ 0) : C.value R.toDescentLaws j ∈ K := ⟨j, rfl, ne⟩
  suffices h : ∃ f : SchwartzBruhat.supportedIn A, ∀ j, ev j f = b j by
    obtain ⟨f, hf⟩ := h
    refine ⟨f.val, fun g hg => f.property g hg, ?_⟩
    funext e
    apply (Z.determination R.toDescentLaws e).eq_of_eval_eq
    exact fun p => (tr ⟨e, p⟩ f.val).trans (hf ⟨e, p⟩)
  refine glueEvaluations (C.value R.toDescentLaws) ev (fun h => C.cutSupported A h)
    (fun h x j _ => C.row_pull R.toDescentLaws h j x.val) b ⟨K, hc, supp⟩ ?_
  intro a
  by_cases ha : a ∈ K
  · obtain ⟨S, hs⟩ := data a ha
    have I : RegularLaws.{u} := ⟨matchingSum, semisimpleOrbitProper, orbitalInterpolation⟩
    obtain ⟨f, hf, val⟩ := S.block.prescribe I U ho hs (fun j => b j.val)
    have hagree := S.agree _ _ y (Z.transfer_fixed R compat top (Z.X.tests.classOf f)) hy
      (fun j => (tr j.val f).trans (val j))
    obtain ⟨W, hw, hopen, haw⟩ := mem_nhds_iff.mp hagree
    obtain ⟨B, hB, haB, hsub⟩ := exists_isClopen_mem_of_isOpen (hopen.inter hv) ⟨haw, hsupp ha⟩
    have hcut : Function.support ((C.pull hB).cut f) ⊆ A := by
      intro x hx
      change (C.pull hB).carrier.indicator f x ≠ 0 at hx
      have hm : x ∈ (C.pull hB).carrier := by
        by_contra hn
        exact hx (Set.indicator_of_notMem hn _)
      rw [Set.indicator_of_mem hm] at hx
      exact ⟨hf hx, (hsub hm).2⟩
    refine ⟨B, haB, hB.isOpen, ⟨(C.pull hB).cut f, fun g hg => hcut hg⟩, fun j hj => ?_⟩
    classical
    exact (C.row_pull R.toDescentLaws hB j f).trans
      ((ite_eq_left hj).trans ((tr j f).symm.trans (hw (hsub hj).1 j rfl)))
  · refine ⟨Kᶜ, ha, hc.isClosed.isOpen_compl, 0, fun j hj => ?_⟩
    rw [map_zero]
    exact (not_ne_iff.mp (mt (supp j) hj)).symm

include compat in
/-- Use the union of the local interpolation domains to keep a cuspidal lift
away from every rational translate of a proper Levi row. -/
theorem fiberLift_cuspidal (y : (Z.diagram R.toDescentLaws).Elliptic)
    (hy : Z.topFixed R.toDescentLaws y)
    (lift : ∀ a ∈ closure (C.rowSupport R.toDescentLaws y), C.strongLifts a)
    (data : ∀ a ∈ C.rowSupport R.toDescentLaws y, Nonempty (C.RegularFiber a))
    {V : Set T} (hv : IsOpen V) (hsupp : C.rowSupport R.toDescentLaws y ⊆ V) :
    ∃ f : SchwartzBruhat (rationalPoints Z.X.G), Function.support f ⊆ C.source ⁻¹' V ∧
      (∀ p (q : (Z.sourceLevi p).L.regular) (g : rationalPoints Z.X.G),
        f ((rationalTwist Z.X.α).conj g ((Z.sourceLevi p).L.ambient q).val) = 0) ∧
      Z.X.tests.classOf f ∈ (Z.diagram R.toDescentLaws).cuspidal ∧
      Z.transfer R.toDescentLaws top (Z.X.tests.classOf f) = y := by
  let S := fun a : ↥(C.rowSupport R.toDescentLaws y) => (data a.val a.property).some
  let U := ⋃ a, (S a).domain
  have ho : IsOpen U := isOpen_iUnion fun a => (S a).isOpen
  have av (p) (q : (Z.sourceLevi p).L.regular) (g : rationalPoints Z.X.G) :
      (rationalTwist Z.X.α).conj g ((Z.sourceLevi p).L.ambient q).val ∉ U := by
    intro h
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp h
    exact (S a).avoids p q g ha
  have inside (a) (ha : a ∈ C.rowSupport R.toDescentLaws y) :
      ∃ P : C.RegularFiber a, ∀ i : ↥(Z.representatives P.block.base).reps, i.val.val ∈ U :=
    ⟨S ⟨a, ha⟩, fun i => Set.mem_iUnion.mpr ⟨⟨a, ha⟩, (S ⟨a, ha⟩).inside i⟩⟩
  obtain ⟨f, h, he⟩ := C.fiberLift R compat top U ho y hy
    (C.compact_rowSupport _ y lift) inside hv hsupp
  have hf := h.trans Set.inter_subset_left
  let P : RegularRegion C R.toDescentLaws :=
    ⟨U, U, Set.Subset.rfl, ho, av, ∅, fun _ h => False.elim h⟩
  exact ⟨f, h.trans Set.inter_subset_right, fun p q g => not_ne_iff.mp fun hn => av p q g (hf hn),
    P.cusp (P.of_regular f hf), he⟩

end Langlands.Endoscopy.SimultaneousTransfer.LocalFamily.ClassChart
