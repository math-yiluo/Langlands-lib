import Langlands.Endoscopy.Classification.AubertCoordinates
import Langlands.Endoscopy.Classification.AubertCharts
import Langlands.Endoscopy.Classification.LocalPrincipalCompatibility
import Langlands.Endoscopy.Classification.LocalPrincipalIncidence
import Langlands.Endoscopy.Classification.LocalPrincipalRows

/-! # From rational matching and incidence to the principal packet comparison -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification
open SimultaneousTransfer TwistedAubert PrincipalCuts PrincipalCuts.Rational Langlands.GroupScheme
open scoped PointInstances
universe u v w i g r o a b d l k
namespace PacketTable.GLComparison
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} (Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H)

/-- A presentation of the ambient rows by a common norm datum on rational points.
The field and schemes are local to the presentation. -/
inductive RationalPresentation : D.PrincipalRows x → Prop where
  | ofCharts {F : Type k} [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] [CharZero F]
      {G T : GroupScheme (Spec (CommRingCat.of F))}
      [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
      [IsAffine T.X.left] [LocallyOfFiniteType T.X.hom] [IsAffineHom T.X.hom]
      {α : G ≅ G} {P : Source α} {A : Auxiliary (Iso.refl T) (Iso.refl T)} {S : Stable A}
      {N : NormData α (Iso.refl T)} (M : MatchingData N P S) (C : Y.Coordinates P)
      (J : OrbitChart (Rational.group S.dg) (connected (B.group x)) 1 1)
      [SecondCountableTopology (D.gl x).glGroup.X] [SecondCountableTopology (connected (B.group x)).X]
      (hm : D.UsesMatchingData x M C.target J)
      (hm₀ : D.UsesMatchingData z.original M C.source (sourceConnected J z)) :
      RationalPresentation (D.rationalRows x M C.target J)

variable {Y} in
theorem RationalPresentation.spec {rows : D.PrincipalRows x}
    (h : RationalPresentation.{u,v,w,i,g,r,o,a,b,d,k} Y rows) :
    D.PresentsRows x rows ∧ Replete rows ∧
      ∀ f t, (D.L x).matching (D.L x).principal f t →
        ∃ f', (D.L z.original).matching (D.L z.original).principal f' (z.connected t) ∧
          Y.transport.inputTrace f = (D.L z.original).extendedTheta f' := by
  cases h with
  | ofCharts M C J hm hm₀ =>
    exact ⟨Transfers.presents_rationalRows M C.target J hm,
      Transfers.replete_rationalRows M C.target J, C.principalKeys J M hm hm₀⟩

/-- Extend the ordinary charts at the zero endoscopic label by restricting
ambient rows to the corresponding pairs of Levi subgroups. -/
def sharedRows (Z : D.OrderedCuts x 0) (e : Z.rows.Relabel (D.packetRows x 0))
    (cut : ∀ s, reflect s = s → Y.CutLevi s) (rows : D.PrincipalRows x) :
    Y.PrincipalExtension Z e where
  cut := cut
  rows := rows
  levis := (Y.ofRows (Z.ordinaryChart e)
    (fun q => Z.ambient.ordinaryConstant (B.acting_zero x) (Z.ambientIndex e q)) cut rows).levis

end PacketTable.GLComparison

open PacketTable

theorem LocalSystem.principal_of_rational
    (hp : LocalSystem.PrincipalCompatibilityStatement.{u,v,w,i,g,r,o,a,b,d,l})
    (hi : GLComparison.PrincipalIncidenceStatement.{u,v,w,i,g,r,o,a,b,d})
    {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    {K : Option (Quadratic W)} {n : ℕ} (U : (L.table K).AubertFamily.{u,v,w,i,g,r,o,l} n)
    (x : Key K) (h : x.G.degree ≤ n) (c : x.G.CoTempered x.ψ)
    {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p} {H : E.TopologicalData}
    (Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} (L.transfer K) (U.source x h c).swap H)
    (hθ : Function.Involutive Y.X.θ)
    (M : (L.table K).Models) (he : U.J = (L.table K).duality M)
    (Z : (L.transfer K).OrderedCuts x 0) (e : Z.rows.Relabel ((L.transfer K).packetRows x 0))
    (hmodel : M.Induction x 0 Z.ambient)
    (cut : ∀ s, reflect s = s → Y.CutLevi s) (rows : (L.transfer K).PrincipalRows x)
    (hr : GLComparison.RationalPresentation.{u,v,w,i,g,r,o,a,b,d,k} Y rows)
    (hc : (Y.sharedRows Z e cut rows).data.Chambers)
    (h1 : (L.transfer K).ECR1 (U.source x h c).swap.original) :
    U.Principal (L.transfer K) x h c Y.cuts := by
  let := H.topology
  let := Z.connected_secondCountable e
  have ht : Function.Involutive ((L.transfer K).gl x).twist := by
    intro y
    obtain ⟨g, rfl⟩ := Y.target.surjective y
    rw [← Y.newTwist, ← Y.newTwist, hθ g]
  let A := Y.sharedRows Z e cut rows
  obtain ⟨hpres, hrep, hkeys⟩ := hr.spec
  have hcos : A.data.CosetDescent := hi A.data ht inferInstance hrep hc
  have hfac : A.data.FactorDescent := fun _ _ _ _ _ hR => hR
  exact U.principal_of_aubert (L.transfer K) x h c Y.transport.inputTrace Y.cuts
    (hp L U x h c Y A.data ht (fun q _ => A.unimodular q) hpres hcos hfac
      (A.normalized M he hmodel)) hkeys h1 (L.presents K _)

end Langlands.Endoscopy.Classification
