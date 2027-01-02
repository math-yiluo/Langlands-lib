import Langlands.Endoscopy.Classification.LocalAubertDiagram
import Langlands.Endoscopy.Classification.LocalPrincipalCutLeviProof
import Langlands.Endoscopy.Classification.LocalPrincipalMatrixRaysProof

/-! # The pinned GL coordinates of the co-tempered comparison -/

set_option autoImplicit false
noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Parameter Parameter.LocalKind CoTempered TwistedAubert PrincipalCuts PrincipalCuts.Rational
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open _root_.CategoryTheory Langlands.GroupScheme SimultaneousTransfer
open scoped PointInstances _root_.CategoryTheory.MonObj Classical PadicField.CanonicalLocalField
universe u v w i g r o a b d k l

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : B.Swap x}

namespace ParameterCharts
section
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{b} p} {E : Extension F}
    {σ : E.field ≃ₐ[F.Carrier] E.field} {hσ : σ * σ = 1}

private theorem transport_pinning (hc : letI := (fieldData F E).topology; Continuous σ)
    {a b : Key K} {N : ℕ} (hN : N = b.G.degree) (rep : MixedSign.Space.{b, max b d} F E N)
    (finite : letI := (fieldData F E).topology; rep.HasFiniteLength) (action : rep ≃ₗ[ℂ] rep)
    (twists : letI := (fieldData F E).topology
      ∀ g v, action (rep.representation g v) = rep.representation (glTwist σ N hσ g) (action v))
    (shape : GeneralLinear.BlockShape N)
    (supported : (MixedOperators.sourceComplex σ hσ hc rep finite action twists).Supported shape)
    (src : MixedOperators.Row σ hσ rep action (D.gl a))
    {U : MixedSign.Space.{b, max b d} F E N} {op : U ≃ₗ[ℂ] U}
    (tgt : MixedOperators.Row σ hσ U op (D.gl b)) :
    letI := (fieldData F E).topology
    let Y := MixedFactorSign.transport hc hN rep finite action twists shape supported src tgt
    (∀ g : Langlands.GeneralLinear N E.field, Y.target (hN ▸ g) = tgt.group g) ∧
    (∀ g, Y.X.θ g = glTwist σ b.G.degree hσ g) := by
  subst hN
  exact ⟨fun _ => rfl,fun _ => rfl⟩

end

variable {P : StarPlace.{b,u} W} {M : StarFieldModels P B}
    (C : ParameterCharts.{u,v,w,i,g,r,o,a,b,d,k} D s M)

private local instance : CharZero P.F.Carrier :=
  Algebra.charZero_of_charZero (Padic P.p) P.F.Carrier

/-- The row comparison with the target chart and pinned matrix twist retained
through the identification of the one-summand degree. -/
structure Pinned (β : ℂ) where
  X : MeasuredComparison.{u,v,w,i,g,r,o,a,b,d} D s (fieldData P.F P.E) C.change β
  target : letI := C.ga; letI := C.gt; letI := C.gh
    letI := C.ta; letI := C.tt; letI := C.th
    letI := C.oldGL; letI := C.oldGroup; letI := C.newGL; letI := C.newGroup
    letI := (fieldData P.F P.E).topology
    let h : (∑ _ : Fin 1, x.G.degree) = x.G.degree := Fintype.sum_unique _
    ∀ z, X.Y.target (h ▸ C.charts.coord z) = C.charts.C'.e z
  twist : letI := (fieldData P.F P.E).topology
    ∀ g, X.Y.X.θ g = glTwist C.ctx.σ x.G.degree C.ctx.square g

private theorem connected_back {A A' : B.C.G} (e : A = A')
    (z : (connected (B.Y.group A)).X) :
    connectedMap (B := B) e.symm (connectedMap (B := B) e z) = z := by
  cases e
  rfl

theorem parameterParity : ∀ j, C.ctx.Parity (M.parameterFamily s j) x.G.blockSign := by
  intro j
  have h := M.parameterRep_parity s.original C.pos C.extension
  unfold MixedOperators.RowContext.Parity
  rw [C.lift]
  cases hl : P.lift <;> rw [hl] at h <;> exact h

set_option maxHeartbeats 3600000 in
/-- The two rows giving the sign furnish a pinned comparison on these charts. -/
theorem nonempty_pinned {I : InfinitesimalData.{u,v,w,l} B.C}
    (hp : B.Presents x) (weights : MixedAllWeights.Comparison M I) :
    Nonempty (C.Pinned (I.beta (B.P x).blocks)) := by
  let := C.ga; let := C.gt; let := C.gh
  let := C.ta; let := C.tt; let := C.th
  let := C.oldGL; let := C.oldGroup; let := C.newGL; let := C.newGroup
  let := (fieldData P.F P.E).topology
  let A := M.parameterFamily s
  have hn : (∑ _ : Fin 1, x.G.degree) = x.G.degree := Fintype.sum_unique _
  have hd : 0 < ∑ _ : Fin 1, x.G.degree := hn.symm ▸ C.pos
  have parity := C.parameterParity
  obtain ⟨src⟩ := C.ctx.existsRow arthurRow parity hd
  obtain ⟨tgt⟩ := C.ctx.existsRow arthurRow (X := fun j => swapRep (A j))
    (ε := x.G.blockSign) (fun j => MixedOperators.swap_parity C.ctx.lift (A j) (parity j)) hd
  obtain ⟨R,hr⟩ := C.charts.src src
  obtain ⟨T,ht⟩ := C.charts.tgt tgt
  have hs := C.ctx.temperedComparison_of_columnWeyl columnWeyl A parity
    (M.parameterFamily_tempered s) (fun _ => C.pos) src tgt
  obtain ⟨S,hS,hβ⟩ := MixedFactorSign.detects C.ctx.continuous hn src.rep src.finite
    src.action src.twists R T hs
  let V := MixedFactorSign.transport C.ctx.continuous hn src.rep src.finite src.action
    src.twists S hS R T
  let Y := V.forSwap s
  have hY : Y.transport.changeGL = MixedComparisonKeys.rowChange R T :=
    MixedComparisonKeys.transport_changeGL C.ctx.continuous hn src.rep src.finite
      src.action src.twists S hS R T
  have ha : ∀ z, Y.transport.changeGL (C.charts.C'.e z) = C.charts.C.e z := by
    intro z
    rw [hY, ← ht z, ← hr z]
    change R.group (T.group.symm (T.group (C.charts.coord z))) = R.group (C.charts.coord z)
    rw [ContinuousMulEquiv.symm_apply_apply]
  have hb : ∀ z, connectedMap (B := B) s.packetGroup_eq.symm (C.charts.J'.e z) =
      C.charts.J.e z := by
    intro z
    rw [← C.charts.connects z]
    exact connected_back (B := B) s.packetGroup_eq _
  obtain ⟨hH,hM⟩ := Y.measured_of_matchingData C.charts.C' C.charts.J' C.charts.C
    C.charts.J ha hb C.charts.uses' C.charts.uses
  have he : Y.transport.changeGL = C.change := by
    refine ContinuousMulEquiv.ext fun w => ?_
    obtain ⟨z,rfl⟩ := C.charts.C'.e.surjective w
    rw [ha z]
    exact congrArg C.charts.C.e (C.charts.C'.e.symm_apply_apply z).symm
  obtain ⟨target,twist⟩ := transport_pinning C.ctx.continuous hn src.rep src.finite
    src.action src.twists S hS R T
  rw [← M.parameterFamily_sign s hp weights, ← C.lift]
  exact ⟨⟨Y,he,hH,hM,(V.forSwap_detects s _).mpr hβ⟩,
    fun z => (target _).trans (ht z),twist⟩

/-- A single choice before making any support or Levi choices. -/
def pinned {I : InfinitesimalData.{u,v,w,l} B.C}
    (hp : B.Presents x) (weights : MixedAllWeights.Comparison M I) :
    C.Pinned (I.beta (B.P x).blocks) :=
  Classical.choice (C.nonempty_pinned hp weights)

variable {C} {β : ℂ} (J : C.Pinned β)

include J in
theorem Pinned.involutive : Function.Involutive (D.gl x).twist := by
  let := (fieldData P.F P.E).topology
  intro z
  obtain ⟨g,rfl⟩ := J.X.Y.target.surjective z
  rw [← J.X.Y.newTwist, ← J.X.Y.newTwist, J.twist, J.twist]
  exact congrArg J.X.Y.target (glTwist_involutive C.ctx.σ _ C.ctx.square g)

/-- Fix a normalized Jacquet model at each invariant cut of this comparison. -/
def Pinned.cuts (q : Cuts x.G.degree) (hq : reflect q = q) : J.X.Y.CutLevi q :=
  Classical.choice (GLComparison.cutLevi J.X.Y J.involutive q hq)

variable (Z : D.OrderedCuts x 0) (e : Z.rows.Relabel (D.packetRows x 0))

/-- The matrix version of the geometric input on the normalized cuts. It uses
one choice of central elements and chambers per invariant cut, for all tests. -/
def Pinned.MatrixRays : Prop :=
  letI := C.ga; letI := C.gt; letI := C.gh
  letI := C.ta; letI := C.tt; letI := C.th
  letI := C.oldGL; letI := C.oldGroup; letI := C.newGL; letI := C.newGroup
  let M₀ := C.matching
  let R := MatchingData.ofFactors M₀.factors M₀.compatible M₀.trivial M₀.ordinary
  let rows := D.rationalRows x R C.charts.C' C.charts.J'
  (J.X.Y.sharedRowsOver P.F.Carrier Z e J.cuts rows).data.MatrixRays R C.charts.C' C.charts.J'

set_option maxHeartbeats 2600000 in
/-- Produce principal geometry on the same comparison as the sign and the
same ambient constant terms as the ordered character calculation. -/
theorem Pinned.geometry
    (hlevi : ∀ q ∈ standard x.G, (Z.ordinaryChart e q).levi.ReductivePoints P.F.Carrier)
    (rays : J.MatrixRays Z e) : J.X.Y.PrincipalGeometry P.F.Carrier Z e := by
  let := C.ga; let := C.gt; let := C.gh
  let := C.ta; let := C.tt; let := C.th
  let := C.oldGL; let := C.oldGroup; let := C.newGL; let := C.newGroup
  refine MeasuredComparison.geometry_of_charted C.ctx C.charts J.X C.parameterParity
    (by rw [Fintype.sum_unique]; exact C.pos) Z e J.cuts hlevi ?_
  exact GLComparison.matrixRays _ _ _ _ rays

end ParameterCharts
end Langlands.Endoscopy.Classification.PacketTable
