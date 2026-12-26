import Langlands.Endoscopy.SimultaneousTransfer.OrbitEquations
import Langlands.Endoscopy.SimultaneousTransfer.FiberLifting
import Langlands.Endoscopy.SimultaneousTransfer.RegularForward

/-! # Propagating matching equations along families of strong rows -/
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
  {T : Type z} [TopologicalSpace T] (C : Z.ClassChart T) (a : T) (e : Z.Ell)

/-- A closed family of lifts covering nearby strong rows up to row moves.
Only the lifts over the central parameter need matching branches. -/
structure BranchCover where
  W : Type u
  [topology : TopologicalSpace W]
  point : W → (Z.main e).N.rows (Z.upper e).E
  closed : IsClosedMap (fun w => (C.parameters e).value (point w))
  branch : ∀ w, (C.parameters e).value (point w) = a →
    ∃ B : (Z.main e).Branch w, B.point = point
  cover : ∀ᶠ t in 𝓝 a, ∀ q : (Z.main e).N.rows (Z.upper e).E, (C.parameters e).value q = t →
    ∃ w, (C.parameters e).value (point w) = t ∧
      Z.rowOrbit ⟨e, point w⟩ = Z.rowOrbit ⟨e, q⟩

attribute [instance] BranchCover.topology

variable {C a e}

omit [CharZero F] in
def BranchCover.ofCompact (U : (C.parameters e).CompactCover a) : C.BranchCover a e where
  W := U.W
  point := U.point
  closed := by
    let := U.hausdorff
    exact fun _ h => (h.isCompact.image U.continuous).isClosed
  branch := U.branch
  cover := by
    filter_upwards [U.cover] with t ht
    intro q hq
    obtain ⟨w, c, hw, hc⟩ := ht q hq
    exact ⟨w, hw, Quot.sound ⟨e, U.point w, q, rfl, rfl, _, c, Or.inl rfl, hc⟩⟩

variable (laws : DescentLaws.{u}) (compat : Z.Compatible)
  (f : Z.X.tests.Test) (y : (Z.diagram laws).Elliptic) (hy : Z.topFixed laws y)

include compat hy in
theorem BranchCover.propagate (U : C.BranchCover a e)
    (center : ∀ j, C.value laws j = a → Z.rowEquation laws f y j) :
    ∀ᶠ t in 𝓝 a, ∀ q : (Z.main e).N.rows (Z.upper e).E, (C.parameters e).value q = t →
      Z.rowEquation laws f y ⟨e, q⟩ := by
  let Y := Z.upper e
  let π := fun w => (C.parameters e).value (U.point w)
  let S := {w : U.W | Z.rowEquation laws f y ⟨e, U.point w⟩}
  have loc : IsLocallyConstant (fun q : Regular Y.φ => Y.tests.eval q (y e)) := by
    obtain ⟨g, hg⟩ := Y.tests.kernel.mkQ_surjective (y e)
    rw [← hg]
    exact laws.locallyConstant Y.H Y.J Y.θ Y.φ Y.E Y.S Y.coherent Y.tori Y.s g
  have near (w : U.W) (hw : π w = a) : w ∈ interior S := by
    obtain ⟨B, hb⟩ := U.branch w hw
    have cont := B.continuous
    have same := B.constant matchingCovariance matchingSum f
    rw [hb] at cont same
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [same, cont.tendsto.eventually (loc.eventually_eq (U.point w).val)]
      with v hv he
    exact hv.trans ((center ⟨e, U.point w⟩ hw).trans he.symm)
  have avoid : a ∈ (π '' (interior S)ᶜ)ᶜ := by
    rintro ⟨w, hn, hw⟩
    exact hn (near w hw)
  have closed : IsClosed (π '' (interior S)ᶜ) := U.closed _ isOpen_interior.isClosed_compl
  filter_upwards [U.cover, closed.isOpen_compl.mem_nhds avoid] with t ht hn
  intro q hq
  obtain ⟨w, hw, he⟩ := ht q hq
  have h : w ∈ interior S := by
    by_contra h
    exact hn ⟨w, h, hw⟩
  have hw' : w ∈ S := interior_subset h
  exact equation_of_orbit laws compat he f y hy hw'

include compat hy in
theorem propagate (U : ∀ e, Nonempty (C.BranchCover a e))
    (center : ∀ j, C.value laws j = a → Z.rowEquation laws f y j) :
    ∀ᶠ t in 𝓝 a, ∀ j, C.value laws j = t → Z.rowEquation laws f y j := by
  filter_upwards [eventually_all.mpr fun e =>
    (U e).some.propagate laws compat f y hy center] with t ht
  exact fun j hj => ht j.1 j.2 hj

include compat hy in
theorem rowSupport_of_branches (U : ∀ e, Nonempty (C.BranchCover a e))
    (ha : a ∈ closure (C.rowSupport laws y)) : a ∈ C.rowSupport laws y := by
  by_contra hn
  have eq (j : Z.RowIndex) : Z.rowEquation laws 0 y j ↔
      (Z.diagram laws).regularEval (Z.rows laws) j y = 0 := by
    change (Z.main j.1).rows.row j.2 0 = _ ↔ _
    rw [map_zero, eq_comm]
    rfl
  have he := propagate laws compat 0 y hy U
    (fun j hj => (eq j).mpr (not_ne_iff.mp fun ne => hn ⟨j, hj, ne⟩))
  apply (mem_closure_iff_frequently.mp ha)
  filter_upwards [he] with t ht
  rintro ⟨j, hj, ne⟩
  exact ne ((eq j).mp (ht j hj))

end Langlands.Endoscopy.SimultaneousTransfer.LocalFamily.ClassChart
