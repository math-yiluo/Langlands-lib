import Langlands.Endoscopy.Classification.LocalPrincipalGeometricInduction

/-! # Measured Levi rows from ambient representatives in parabolic charts -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open SimultaneousTransfer MeasureTheory TwistedAubert Aubert.ActualCutComplex BaseChange
open scoped NNReal
universe u v w i g r o a b d

namespace PrincipalCuts
variable {G : LocalGroup.{g}} {H : LocalGroup.{r}} {M : LocalGroup.{b}} {N : LocalGroup.{d}}
  {θ : MulAut G.X} {τ : MulAut M.X}

/-- The ambient representative lies in the Levi, with full centralizer there,
a proper Levi orbit map and the unipotent change of variables. -/
def Descent.Adapted (P : Descent G θ M τ) (y : Orbit G θ) : Prop :=
  ∃ m : M.X, y.point = P.chart.j m ∧
    (TwistedSpace.ofAut θ).centralizer y.point ≤ P.chart.i.toMonoidHom.range ∧
    IsProperMap (cosetOrbit (TwistedSpace.ofAut τ) m le_rfl) ∧
    ∃ a : ℝ≥0, P.chart.Jacobian m a

/-- The two lists of representatives are in Levi position. The two sets of
relative transfer data are indexed by the same ambient source list. -/
def Row.Adapted (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (P : Descent G θ M τ) (Q : Descent H 1 N 1)
    (S : Row G H θ) : Prop :=
  Function.Injective (fun x : S.source => x.val.point) ∧
  Function.Injective (fun y : S.target => y.val.point) ∧
  (∀ x ∈ S.source, P.Adapted x) ∧ (∀ y ∈ S.target, Q.Adapted y) ∧
  ∃ (b B : Bifactor F S.source),
    B.IsFactor (fun x => S.factor x.val) ∧
    (∀ x, Bifactor.RootRestriction (b.roots x) (B.roots x)) ∧
    (∀ x y, Bifactor.PairingRestriction (b.cycles x y) (B.cycles x y))

/-- The Levi measures, normalized weights and finite row can be constructed
from the adapted ambient row. -/
def MeasuredRowsStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : LocalGroup.{g}} {H : LocalGroup.{r}} {M : LocalGroup.{b}} {N : LocalGroup.{d}}
    {θ : MulAut G.X} {τ : MulAut M.X}
    [SecondCountableTopology M.X] [SecondCountableTopology N.X]
    [M.haar.IsMulRightInvariant] [N.haar.IsMulRightInvariant]
    (P : Descent G θ M τ) (Q : Descent H 1 N 1) (S : Row G H θ),
    S.Adapted F P Q → ∃ R : Row M N τ, R.Restricts F P Q S

end PrincipalCuts

namespace PacketTable.GLComparison
open PrincipalCuts

/-- Take as Levi tests for matching the equations obtained by restricting
individual ambient rows along the two given charts. -/
def ofRows {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} (Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H)
    (ordinary : Label x.G → Ordinary.{g,r} (B.group x))
    (descent : ∀ q, (ordinary q).Constant)
    (cut : ∀ s, reflect s = s → Y.CutLevi s)
    (rows : D.PrincipalRows x) : Y.PrincipalData where
  ordinary := ordinary
  descent := descent
  cut := cut
  rows := rows
  levis := by
    letI := H.topology
    letI := H.valuativeRel
    letI := H.localField
    exact fun s hs t => {R | ∃ S ∈ rows, R.Restricts E.Carrier (cut s hs).data
      (descent (project x.G s t)).data S}

end PacketTable.GLComparison
end Langlands.Endoscopy.Classification
