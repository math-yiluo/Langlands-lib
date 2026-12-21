import Langlands.Endoscopy.Classification.LocalPrincipalDescent
import Langlands.Endoscopy.Classification.SwapPrincipal
import Langlands.Endoscopy.SimultaneousTransfer.LeviBifactor

namespace Langlands.Endoscopy.Classification
open SimultaneousTransfer TwistedAubert Aubert.General
universe u v w i g r o a b d

namespace PrincipalCuts
variable {G : LocalGroup.{g}} {H : LocalGroup.{r}} {M : LocalGroup.{b}} {N : LocalGroup.{d}}
  {θ : MulAut G.X} {τ : MulAut M.X}

/-- Compare the absolute factors on two finite sets of source orbits
through the restriction of root and pairing data and one base value. -/
def Row.Factors (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (R : Row M N τ) (S : Row G H θ) (e : R.source ≃ S.source) :
    Prop :=
  ∃ (b : Bifactor F R.source) (B : Bifactor F S.source),
    b.IsFactor (fun x => R.factor x.val) ∧ B.IsFactor (fun y => S.factor y.val) ∧
    (∀ x, Bifactor.RootRestriction (b.roots x) (B.roots (e x))) ∧
    (∀ x y, Bifactor.PairingRestriction (b.cycles x y) (B.cycles (e x) (e y))) ∧
    (R.source.Nonempty → ∃ x : R.source, R.factor x.val = S.factor (e x).val)

/-- The rational orbits of a Levi row correspond to those in one ambient
row, with the prescribed centralizers, measures and transfer data. -/
def Row.Restricts (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (P : Descent G θ M τ) (Q : Descent H 1 N 1)
    (R : Row M N τ) (S : Row G H θ) : Prop :=
  ∃ (e : R.source ≃ S.source) (f : R.target ≃ S.target),
    (∀ x, P.Extends x.val (e x).val) ∧ (∀ y, Q.Extends y.val (f y).val) ∧
    R.Factors F S e

end PrincipalCuts

namespace PacketTable.GLComparison
open PrincipalCuts

/-- Restriction of the measured orbital data on the selected Levi loci. -/
def PrincipalData.FactorDescent
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H}
    (A : Y.PrincipalData) : Prop :=
  letI := H.topology
  letI := H.valuativeRel
  letI := H.localField
  ∀ s hs, ∀ b ∈ weyl x.G s, ∀ R ∈ A.levis s hs b, ∃ S ∈ A.rows,
    R.Restricts E.Carrier (A.cut s hs).data (A.descent (project x.G s b)).data S

/-- Normalized induction compatibility on principal rows with geometric
restriction data and an involutive twist. -/
def PrincipalGeometricInductionStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H}
    (A : Y.PrincipalData) [SecondCountableTopology (connected (B.group x)).X],
    Function.Involutive (D.gl x).twist →
    (∀ q ∈ standard x.G, letI := (A.ordinary q).na
      IsUnimodularModulus (A.ordinary q).U (A.ordinary q).closed) →
    D.PresentsRows x A.rows → A.FactorDescent → A.Induction

end PacketTable.GLComparison
end Langlands.Endoscopy.Classification
