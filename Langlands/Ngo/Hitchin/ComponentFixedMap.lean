import Langlands.Ngo.Hitchin.TorusEvaluation
import Langlands.Ngo.Hitchin.ComponentFixedNorm

/-! # The map to the fixed torus on the marked cameral component -/

noncomputable section
universe u w d e
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry

namespace Langlands.Ngo.Hitchin.SplitComponent

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {B : Scheme.{u}} {X : Over B} {T C P : Over X.left} {H : GroupScheme X.left}
  {D : Type w} [Group D] {Λ : Type e} {M N : Type u} [AddCommGroup M] [AddCommGroup N]
  {R : RootDatum Λ M N} (δ : D →* R.Aut)
  {π : T ⟶ C} {F : DeckSections P H (weylAction δ)} {α : SchemeAction H T} {hπ : α.IsInvariant π}
  {k : Type u} [Field k] {s : Spec (.of k) ⟶ B} {a : Parameter X C (Over.mk s)}
  {t : Spec (.of k) ⟶ T.left} {r : Spec (.of k) ⟶ P.left}
  {L : Subgroup (SemidirectProduct R.weylGroup D (weylAction δ)) ×
       Subgroup (SemidirectProduct R.weylGroup D (weylAction δ))}
  (A : SplitComponent X π F α hπ a t r L)
  {I : Type d} [Fintype I] [Fintype L.2]
  {J K V : CommGroupScheme (family X (Over.mk s)).left}
  (E : UnitRestriction A.projection.left J) (U : PowerCoordinates J K I)
  (b : Module.Basis I ℤ N) (Q : PowerCoordinates K V L.2)
  {J₀ : CommGroupScheme C.left} {ev : TorusEvaluation X π P J₀ M a}

/-- The map from the specialized group to the fixed torus whose coordinates
are the evaluations of the coordinate characters of the basis on the
tautological frame of the component. -/
def fixedMap (hev : ev.RespectsDeck δ F α hπ) :
    centralizer X J₀ a ⟶ Q.fixedGroup (A.fixedAction δ E U b) :=
  CommGroupScheme.kernelLift (Q.coboundary (A.fixedAction δ E U b))
    (E.evaluationMap A.toSplit U ev fun i => R.toPerfPair.symm (b.coord i))
    ((Q.comp_coboundary_eq_zero _ _).mpr fun g =>
      E.evaluationMap_act A.toSplit U ev δ F α hπ L.2.subtype A.deck A.deck_comm b hev g)

theorem fixedMap_inclusion (hev : ev.RespectsDeck δ F α hπ) :
    A.fixedMap δ E U b Q hev ≫ Q.fixedInclusion (A.fixedAction δ E U b) =
      E.evaluationMap A.toSplit U ev fun i => R.toPerfPair.symm (b.coord i) :=
  CommGroupScheme.kernelLift_ι _ _ _

/-- If the evaluation extends a regular torus chart, the composite of the
fixed map with the inclusion of the fixed torus is a chart map. -/
theorem isChartMap_fixedMap (hev : ev.RespectsDeck δ F α hπ) {rs : C.left.Opens}
    (T₀ : RegularTorusChart rs π P J₀ M) (h : ev.Extends T₀) :
    E.IsChartMap (R := R) A.toSplit U b T₀
      (A.fixedMap δ E U b Q hev ≫ Q.fixedInclusion (A.fixedAction δ E U b)) := by
  rw [fixedMap_inclusion]
  exact E.isChartMap_evaluationMap A.toSplit U ev b T₀ h

end Langlands.Ngo.Hitchin.SplitComponent
