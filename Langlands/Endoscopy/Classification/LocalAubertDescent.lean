import Langlands.Endoscopy.Classification.LocalAubertCharts
import Langlands.Endoscopy.Classification.LocalGeometricAubert
import Langlands.Endoscopy.Classification.AubertPrincipalGeometry
import Langlands.Endoscopy.Classification.LocalPrincipalNormRowsProof
import Langlands.Endoscopy.Classification.LocalPrincipalFactorLineProof
import Langlands.Endoscopy.Classification.LocalPrincipalIncidenceProof
import Langlands.Endoscopy.Classification.LocalPrincipalGeometricInductionProof
import Langlands.Endoscopy.Classification.LocalPrincipalReductionProof
import Langlands.Endoscopy.Classification.OrderedAubertProof

/-! # Assembling the principal and ordered cuts on a fixed Aubert family -/

set_option autoImplicit false
noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet PacketTable PacketTable.AubertFamily CoTempered PrincipalCuts TwistedAubert
open scoped Classical PadicField.CanonicalLocalField
universe u v w i g r o a t l b m d

variable {W : Type u} [Group W] [TopologicalSpace W]

namespace PacketTable.GLComparison
variable {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K}
    {D : B.Transfers.{u,v,w,i,g,r,o,a}} {x : Key K} {z : B.Swap x}
    {p : ℕ} [Fact p.Prime] {E : PadicField.{t} p} {H : E.TopologicalData}
    (Y : GLComparison.{u,v,w,i,g,r,o,a,t,d} D z H)

/-- The normalized principal comparison before applying the character identity
at the original tempered parameter. -/
structure PrincipalForm (J : B.Duality) where
  A : Y.PrincipalData
  norm : A.Normalized J
  jac : A.Jacquet
  ind : A.Induction

/-- Supply all the steps over the base field except the three implications
from coset descent to the Jacquet comparison. -/
theorem baseSteps_of_jacquet
    (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (hc : PrincipalCosetsStatement.{u,v,w,i,g,r,o,a,t,d})
    (hd : DeepLiftsStatement.{u,v,w,i,g,r,o,a,t,d})
    (hj : JacquetStatement.{u,v,w,i,g,r,o,a,t,d}) :
    BaseSteps.{u,v,w,i,g,r,o,a,t,d,l} Y F where
  incidence := principalIncidenceOver F
  lifts h hs := h.lifts SimultaneousTransfer.Bifactor.leviBifactor hs
  charts A _ ht hu := A.traceCharts ht hu
  cosets := hc
  deep := hd
  jacquet := hj
  descent := principalDescent
  trace := principalTrace
  induction := principalInduction
  reduction := LocalSystem.principalReduction

/-- Use the ambient induction model of the ordered cut at zero. Both descents
use the restrictions of the same rational rows, over the same base field. -/
theorem principalForm_of_geometry
    {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (hi : NormIncidenceStatement.{t,g,g,0}) (hf : NormFamilyStatement.{t,g,g,t,g})
    (steps : BaseSteps.{u,v,w,i,g,r,o,a,t,d,l} Y F)
    (M : B.Models) {J : B.Duality} (he : J = B.duality M)
    (Z : D.OrderedCuts x 0) (e : Z.rows.Relabel (D.packetRows x 0))
    (inputs : Z.Inputs M) (geo : Y.PrincipalGeometry F Z e) :
    Nonempty (Y.PrincipalForm J) := by
  obtain ⟨hθ,cut,rows,hr,hc⟩ := geo.spec normRows hi factorLine hf
  let := H.topology
  let := Z.connected_secondCountable e
  have ht : Function.Involutive (D.gl x).twist := by
    intro y
    obtain ⟨g, rfl⟩ := Y.target.surjective y
    rw [← Y.newTwist, ← Y.newTwist, hθ g]
  let A := Y.sharedRowsOver F Z e cut rows
  obtain ⟨hpres,hrep,_⟩ := hr.spec
  have hcos : A.data.CosetDescent := steps.incidence A.data ht inferInstance hrep hc
  have hrow : A.data.RowDescent := by
    intro s hs t _ R hR
    obtain ⟨S,hS,hres⟩ := hR
    exact steps.lifts hres hS
  have hJ := steps.jacquet Y A.data (steps.deep Y A.data hpres (steps.cosets Y A.data hcos))
  obtain ⟨ho,hg⟩ := steps.trace A.data (steps.charts A.data ht (fun q _ => A.unimodular q))
  have hI := steps.induction Y A.data hpres (steps.descent A.data hrow) ho hg
  exact ⟨A.data, A.normalized M he inputs.1, hJ, hI⟩

end PacketTable.GLComparison

namespace LocalSystem
variable {L : LocalSystem.{u,v,w,i,g,max g (t+1) r,o,a} W}
    {G : Index (Quadratic W)} {ψ : G.Param} {c : G.CoTempered ψ} {P : StarPlace.{t,u} W}
    (ops : (L.table G.extension).GeometricOperators.{u,v,w,i,g,r,o,t} P.F.Carrier)
    (U : (L.table G.extension).AubertFamily.{u,v,w,i,g,max g (t+1) r,o,l} G.degree)
    (bases : U.Bases) (M : StarFieldModels P (L.table G.extension))
    (coord : PacketCoordinates (L.table G.extension))
    (signs : ops.SignInput.{u,v,w,i,g,r,o,t,l,t,b,m} bases M)
    (endo : OrderedData (L.row.transfer G.extension) M ops.operators.models
      (U.source (G.key ψ) le_rfl c).swap)
    {change : ((L.row.transfer G.extension).gl (G.key ψ)).glGroup.X ≃ₜ*
      ((L.row.transfer G.extension).gl (U.source (G.key ψ) le_rfl c).swap.original).glGroup.X}
    (X : MeasuredComparison.{u,v,w,i,g,max g (t+1) r,o,a,t,d} (L.row.transfer G.extension)
      (U.source (G.key ψ) le_rfl c).swap (P.E.asPadicField (p := P.p)).canonicalTopologicalData
      change (U.R.beta ((L.table G.extension).P (G.key ψ)).blocks))

/-- Install the measured comparison without replacing the family, the sign
models or the comparison's cuts. -/
def GeometricData.ofMeasured (A : X.Y.PrincipalForm U.J) :
    GeometricData.{u,v,w,i,g,r,o,a,t,l,b,m,d} L ψ c P where
  ops := ops
  U := U
  bases := bases
  M := M
  coord := coord
  signs := signs
  endoscopy := endo
  Y := X.Y
  principal := A.A
  norm := A.norm
  jac := A.jac
  ind := A.ind
  haar := X.haar
  matching := X.matching
  detects := X.detects

private local instance : CharZero P.F.Carrier :=
  Algebra.charZero_of_charZero (Padic P.p) P.F.Carrier

include ops U bases M coord signs endo X in
/-- The zero representative supplies the principal normalization. The family
and the measured comparison survive the construction even before assignment. -/
theorem geometric_of_measured
    (hi : NormIncidenceStatement.{t,g,g,0}) (hf : NormFamilyStatement.{t,g,g,t,g})
    (hc : GLComparison.PrincipalCosetsStatement.{u,v,w,i,g,max g (t+1) r,o,a,t,d})
    (hd : GLComparison.DeepLiftsStatement.{u,v,w,i,g,max g (t+1) r,o,a,t,d})
    (hj : GLComparison.JacquetStatement.{u,v,w,i,g,max g (t+1) r,o,a,t,d})
    (Z : (L.row.transfer G.extension).OrderedCuts (G.key ψ) 0)
    (e : Z.rows.Relabel ((L.row.transfer G.extension).packetRows (G.key ψ) 0))
    (inputs : Z.Inputs ops.operators.models) (geo : X.Y.PrincipalGeometry P.F.Carrier Z e) :
    ∃ H : GeometricData.{u,v,w,i,g,r,o,a,t,l,b,m,d} L ψ c P, H.U = U ∧
      HEq H.Y X.Y ∧ (U.Assigned → ∀ C : Comparisons W, (L.row.claims C).Hypothesis511 G →
        H.Conclusion) := by
  have steps := X.Y.baseSteps_of_jacquet.{u,v,w,i,g,max g (t+1) r,o,a,t,l,d}
    P.F.Carrier hc hd hj
  obtain ⟨A⟩ := X.Y.principalForm_of_geometry hi hf steps ops.operators.models
    signs.duality Z e inputs geo
  let H := GeometricData.ofMeasured ops U bases M coord signs endo X A
  refine ⟨H,rfl,HEq.rfl,?_⟩
  intro ha C hh
  exact H.of_hypothesis511 principalReduction orderedAubert ha C hh

end LocalSystem
end Langlands.Endoscopy.Classification
