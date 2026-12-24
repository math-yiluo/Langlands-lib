import Langlands.Endoscopy.Classification.AubertAmbient
import Langlands.Endoscopy.Classification.AubertFactorData
import Langlands.Endoscopy.Classification.AubertBaseDescent
import Langlands.Endoscopy.Classification.AubertNormDescent

/-! # Principal comparison from the measured norm datum at both keys -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification
open PrincipalCuts PrincipalCuts.Rational SimultaneousTransfer Langlands.GroupScheme TwistedAubert
open scoped PointInstances
universe u v w i g r o a b d l

namespace PacketTable.GLComparison
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} (Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H)
    (F : Type b) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]

/-- Both packet matching predicates come from the same factors and measures.
The ordinary charts at zero also serve as the ordinary charts for the principal cuts. -/
inductive PrincipalGeometry (Z : D.OrderedCuts x 0) (e : Z.rows.Relabel (D.packetRows x 0)) :
    Prop where
  | ofFactors {G T : GroupScheme (Spec (CommRingCat.of F))}
      [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
      [IsAffine T.X.left] [LocallyOfFiniteType T.X.hom] [IsAffineHom T.X.hom]
      {α : G ≅ G} {L : Auxiliary (Iso.refl T) (Iso.refl T)} {S : Stable L}
      {N : NormData α (Iso.refl T)}
      (A : Y.SchemeModel α) (m : OrbitalMeasures α A.dg) (same : Y.transport.SameHaar)
      (J : OrbitChart (Rational.group S.dg) (connected (B.group x)) 1 1)
      (factors : Factors N (A.source m) S) (compat : N.CompatibleMeasures (A.source m) S)
      (ord : Rational.Ordinary S) (ht : IsConnectedReductive T)
      (cut : ∀ s, reflect s = s → Y.CutLevi s)
      (hlevi : ∀ q ∈ standard x.G, (Z.ordinaryChart e q).levi.ReductivePoints F)
      (tests :
        letI := Y.ambientHaar.2
        letI := Z.connected_secondCountable e
        let M := MatchingData.ofFactors factors compat (A.source_trivial m) ord
        let C := A.coordinates m same
        D.UsesMatchingData x M C.target J ∧
        D.UsesMatchingData z.original M C.source (sourceConnected J z) ∧
        (Y.sharedRowsOver F Z e cut (D.rationalRows x M C.target J)).data.RationalRays
          M C.target J) :
      PrincipalGeometry Z e

variable {Y F} {Z : D.OrderedCuts x 0} {e : Z.rows.Relabel (D.packetRows x 0)}

theorem PrincipalGeometry.spec (h : Y.PrincipalGeometry F Z e)
    (hr : NormRowsStatement.{b,g,g}) (hi : NormIncidenceStatement.{b,g,g,0})
    (hl : FactorLineStatement.{b,g,g}) (hf : NormFamilyStatement.{b,g,g,b,g}) :
    Function.Involutive Y.X.θ ∧
    ∃ (cut : ∀ s, reflect s = s → Y.CutLevi s) (rows : D.PrincipalRows x),
      RationalPresentation.{u,v,w,i,g,r,o,a,b,d,b} Y rows ∧
      (Y.sharedRowsOver F Z e cut rows).data.ChambersOver F := by
  cases h with
  | ofFactors A m same J factors compat ord ht cut hlevi tests =>
    let := Y.ambientHaar.2
    let := Z.connected_secondCountable e
    let M := MatchingData.ofFactors factors compat (A.source_trivial m) ord
    let C := A.coordinates m same
    let rows := D.rationalRows x M C.target J
    obtain ⟨hm,hm₀,hgeom⟩ := tests
    exact ⟨A.involutive,cut,rows,.ofCharts M C J hm hm₀,
      (Y.sharedRowsOver F Z e cut rows).data.chambers_of_norm M C.target J
        hr hi hl hf ht hlevi rfl hgeom⟩

end PacketTable.GLComparison

open PacketTable

/-- Apply the principal comparison to the packet model with the given norm geometry. -/
theorem LocalSystem.principal_of_geometry
    {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (hr : NormRowsStatement.{b,g,g}) (hi : NormIncidenceStatement.{b,g,g,0})
    (hl : FactorLineStatement.{b,g,g}) (hf : NormFamilyStatement.{b,g,g,b,g})
    {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    {K : Option (Quadratic W)} {n : ℕ} (U : (L.table K).AubertFamily.{u,v,w,i,g,r,o,l} n)
    (x : Key K) (h : x.G.degree ≤ n) (c : x.G.CoTempered x.ψ)
    {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p} {H : E.TopologicalData}
    (Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} (L.transfer K) (U.source x h c).swap H)
    (steps : GLComparison.BaseSteps.{u,v,w,i,g,r,o,a,b,d,l} Y F)
    (M : (L.table K).Models) (he : U.J = (L.table K).duality M)
    (Z : (L.transfer K).OrderedCuts x 0) (e : Z.rows.Relabel ((L.transfer K).packetRows x 0))
    (hmodel : M.Induction x 0 Z.ambient) (geo : Y.PrincipalGeometry F Z e)
    (h1 : (L.transfer K).ECR1 (U.source x h c).swap.original) :
    U.Principal (L.transfer K) x h c Y.cuts := by
  obtain ⟨hθ,cut,rows,hpres,hch⟩ := geo.spec hr hi hl hf
  exact L.principal_of_base U x h c Y steps hθ M he Z e hmodel cut rows hpres hch h1

end Langlands.Endoscopy.Classification
