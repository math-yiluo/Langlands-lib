import Langlands.Endoscopy.Classification.LocalAubertRational
import Langlands.Endoscopy.Classification.LocalAubertDescent
import Langlands.Endoscopy.Classification.SwapCoordinates
import Langlands.Endoscopy.CoTempered.FieldExchangeProof
import Langlands.Endoscopy.TwistedAubert.ColumnWeylProof
import Langlands.Endoscopy.Classification.LocalPrincipalNormIncidenceProof
import Langlands.Endoscopy.Classification.LocalPrincipalNormFamilyProof
import Langlands.Endoscopy.Classification.LocalPrincipalLiftsProof
import Langlands.Endoscopy.Classification.LocalPrincipalJacquetProof

/-! # The common Arthur and ordered diagram at a co-tempered parameter -/

set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification
open Packet PacketTable PacketTable.AubertFamily CoTempered PrincipalCuts PrincipalCuts.Rational
open TwistedAubert SimultaneousTransfer Langlands.GroupScheme
open Langlands.LocalFactor CommonClosure
open scoped Classical PointInstances PadicField.CanonicalLocalField
universe u v w i g r o a t l b m d k

variable {W : Type u} [Group W] [TopologicalSpace W] {P : StarPlace.{t,u} W}

private local instance : CharZero P.F.Carrier :=
  Algebra.charZero_of_charZero (Padic P.p) P.F.Carrier

namespace PacketTable
variable {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K}
    {x : Key K}

/-- The matching over the base field and the two presentations of the single
Arthur row. No terminal comparison or choice of principal cuts is included. -/
structure ParameterCharts (D : B.Transfers.{u,v,w,i,g,r,o,a}) (z : B.Swap x)
    (M : StarFieldModels P B) where
  ctx : MixedOperators.RowContext.{t,k,d} P.F P.E
  pos : 0 < x.G.degree
  extension : K = none ↔ P.lift = none
  lift : ctx.lift = P.lift
  G : GroupScheme (Spec (CommRingCat.of P.F.Carrier))
  T : GroupScheme (Spec (CommRingCat.of P.F.Carrier))
  [ga : IsAffine G.X.left]
  [gt : LocallyOfFiniteType G.X.hom]
  [gh : IsAffineHom G.X.hom]
  [ta : IsAffine T.X.left]
  [tt : LocallyOfFiniteType T.X.hom]
  [th : IsAffineHom T.X.hom]
  α : G ≅ G
  Q : Source α
  L : Auxiliary (Iso.refl T) (Iso.refl T)
  S : Stable L
  N : NormData α (Iso.refl T)
  matching : MatchingData N Q S
  [oldGL : SecondCountableTopology (D.gl z.original).glGroup.X]
  [oldGroup : SecondCountableTopology (connected (B.group z.original)).X]
  [newGL : SecondCountableTopology (D.gl x).glGroup.X]
  [newGroup : SecondCountableTopology (connected (B.group x)).X]
  charts : MixedKeyRows.ChartedKeys ctx.σ ctx.square ctx.ψ ctx.c D (M.parameterFamily z)
    z.original x z.packetGroup_eq matching

namespace ParameterCharts
variable {D : B.Transfers.{u,v,w,i,g,r,o,a}} {z : B.Swap x} {M : StarFieldModels P B}
    (C : ParameterCharts.{u,v,w,i,g,r,o,a,t,d,k} D z M)
    {I : InfinitesimalData.{u,v,w,l} B.C} (hp : B.Presents x)
    (weights : MixedAllWeights.Comparison M I)

/-- The change is fixed by the common source coordinates. -/
def change : (D.gl x).glGroup.X ≃ₜ* (D.gl z.original).glGroup.X := by
  letI := C.ga; letI := C.gt; letI := C.gh
  letI := C.ta; letI := C.tt; letI := C.th
  letI := C.oldGL; letI := C.oldGroup; letI := C.newGL; letI := C.newGroup
  exact C.charts.change

set_option maxHeartbeats 2000000 in
/-- Fix the comparison before specifying the rational rays. The column Weyl
identity and the parameter parity give the detector in the packet coordinates. -/
def measured : MeasuredComparison.{u,v,w,i,g,r,o,a,t,d} D z (fieldData P.F P.E)
    C.change (I.beta (B.P x).blocks) := by
  letI := C.ga; letI := C.gt; letI := C.gh
  letI := C.ta; letI := C.tt; letI := C.th
  letI := C.oldGL; letI := C.oldGroup; letI := C.newGL; letI := C.newGroup
  exact Classical.choice (Swap.measured_parameter M C.ctx C.charts columnWeyl C.pos C.extension
    C.lift hp weights)

variable (Z : D.OrderedCuts x 0) (e : Z.rows.Relabel (D.packetRows x 0))
    (cut : ∀ q, reflect q = q → (C.measured hp weights).Y.CutLevi q)

/-- Rational rays for the canonical representatives of the charted matching.
The ordinary side is the ambient part of the ordered cut at zero. -/
def Rays : Prop :=
  letI := C.ga; letI := C.gt; letI := C.gh
  letI := C.ta; letI := C.tt; letI := C.th
  letI := C.oldGL; letI := C.oldGroup; letI := C.newGL; letI := C.newGroup
  let M₀ := C.matching
  let R := MatchingData.ofFactors M₀.factors M₀.compatible M₀.trivial M₀.ordinary
  let rows := D.rationalRows x R C.charts.C' C.charts.J'
  ((C.measured hp weights).Y.sharedRowsOver P.F.Carrier Z e cut rows).data.RationalRays
    R C.charts.C' C.charts.J'

set_option maxHeartbeats 2400000 in
/-- Recover principal geometry for precisely the comparison carrying the sign. -/
theorem geometry
    (hlevi : ∀ q ∈ standard x.G, (Z.ordinaryChart e q).levi.ReductivePoints P.F.Carrier)
    (rays : C.Rays hp weights Z e cut) :
    (C.measured hp weights).Y.PrincipalGeometry P.F.Carrier Z e := by
  let := C.ga; let := C.gt; let := C.gh
  let := C.ta; let := C.tt; let := C.th
  let := C.oldGL; let := C.oldGroup; let := C.newGL; let := C.newGroup
  have parity : ∀ j, C.ctx.Parity (M.parameterFamily z j) x.G.blockSign := by
    intro j
    have h := M.parameterRep_parity z.original C.pos C.extension
    unfold MixedOperators.RowContext.Parity
    rw [C.lift]
    cases hl : P.lift <;> rw [hl] at h <;> exact h
  exact MeasuredComparison.geometry_of_charted C.ctx C.charts (C.measured hp weights) parity
    (by rw [Fintype.sum_unique]; exact C.pos) Z e cut hlevi rays

end ParameterCharts
end PacketTable
namespace LocalSystem
variable {L : LocalSystem.{u,v,w,i,g,max g (t+1) r,o,a} W}
    {G : Index (Quadratic W)} {ψ : G.Param} {c : G.CoTempered ψ}
    (ops : (L.table G.extension).GeometricOperators.{u,v,w,i,g,r,o,t} P.F.Carrier)
    (U : (L.table G.extension).AubertFamily.{u,v,w,i,g,max g (t+1) r,o,l} G.degree)
    (bases : U.Bases) (M : StarFieldModels P (L.table G.extension))
    (coord : PacketCoordinates (L.table G.extension))
    (signs : ops.SignInput.{u,v,w,i,g,r,o,t,l,t,b,m} bases M)
    (C : ParameterCharts.{u,v,w,i,g,max g (t+1) r,o,a,t,d,k} (L.row.transfer G.extension)
      (U.source (G.key ψ) le_rfl c).swap M)
    (weights : MixedAllWeights.Comparison M U.R)

include ops U bases M coord signs C weights in
set_option maxHeartbeats 2600000 in
/-- Ordered and principal transfer on one system. At the identity, the same
ordered cut supplies both the ambient induction and the ordinary Levi charts. -/
theorem geometric_of_diagram
    (hc : GLComparison.PrincipalCosetsStatement.{u,v,w,i,g,max g (t+1) r,o,a,t,d})
    (Z : ∀ s, (L.row.transfer G.extension).OrderedCuts (G.key ψ) s)
    (e : ∀ s, (Z s).rows.Relabel ((L.row.transfer G.extension).packetRows (G.key ψ) s))
    (inputs : ∀ s, (Z s).Inputs ops.operators.models)
    (original : ∀ s, (Z s).OriginalRows (U.source (G.key ψ) le_rfl c).swap)
    (tw : (L.table G.extension).CommonTwist M.rep)
    (choices : (L.row.transfer G.extension).CatalogChoices M.rep (U.source (G.key ψ) le_rfl c).swap)
    (cut : ∀ q, reflect q = q → (C.measured (L.presents _ _) weights).Y.CutLevi q)
    (hlevi : ∀ q ∈ standard G, ((Z 0).ordinaryChart (e 0) q).levi.ReductivePoints P.F.Carrier)
    (rays : C.Rays (L.presents _ _) weights (Z 0) (e 0) cut) :
    ∃ H : GeometricData.{u,v,w,i,g,r,o,a,t,l,b,m,d} L ψ c P, H.U = U ∧
      HEq H.Y (C.measured (L.presents _ _) weights).Y ∧
      (U.Assigned → ∀ A : Comparisons W, (L.row.claims A).Hypothesis511 G → H.Conclusion) := by
  have endo : OrderedData (L.row.transfer G.extension) M ops.operators.models
      (U.source (G.key ψ) le_rfl c).swap :=
    OrderedData.of_catalog fieldExchange coord M.models M (field_isInducing M _).continuous
      tw choices (fun s => ⟨Z s, inputs s, original s⟩)
  have geo := C.geometry (L.presents _ _) weights (Z 0) (e 0) cut hlevi rays
  exact geometric_of_measured ops U bases M coord signs endo (C.measured (L.presents _ _) weights)
    normIncidence normFamily hc GLComparison.deepLifts GLComparison.principalJacquet
    (Z 0) (e 0) (inputs 0) geo

end LocalSystem
end Langlands.Endoscopy.Classification
