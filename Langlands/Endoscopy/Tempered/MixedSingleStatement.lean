import Langlands.Endoscopy.Tempered.CompositeBlockStatement
import Langlands.Endoscopy.Tempered.CycleFactorTransferStatement
import Langlands.Endoscopy.Generic.TableInduction

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet MeasureTheory HarmonicAnalysis
open _root_.Topology BaseChange QuotientIntegration TraceFormula
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace
open scoped Classical
universe u v w i g r o a z d b

namespace MixedSingle

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} (D : B.Transfers.{u,v,w,i,g,r,o,a})

/-- A one-group transfer chart for ordinary, principal or composite data.
In the composite case only the whole sum of target tensors needs to match. -/
def Chart (X Y : LocalGroup.{g}) (Single : SchwartzBruhat X.X → ℂ → Prop)
    (S : Distribution Y.X) (M : SchwartzBruhat X.X → SchwartzBruhat Y.X → Prop) : Prop :=
  (∃ (V : Type z) (_ : AddCommGroup V) (_ : Module ℂ V) (π : Representation ℂ X.X V)
      (hπ : IsAdmissible π) (α : X.X ≃ₜ* Y.X) (c : Y.Irr.{g,r}),
    Single = (fun f t => Character.distribution X.haar π hπ f = t) ∧
    X.haar.map α = Y.haar ∧ Nonempty (π.Equiv ((Y.model c).representation.comp α.toMonoidHom)) ∧
    S = Y.theta c ∧ ∀ f, M f (Hecke.TestFunction.pullback α.symm.toHomeomorph f)) ∨
  (∃ (y : Key K) (α : X.X ≃ₜ* (D.gl y).glGroup.X) (β : (B.group y).X ≃ₜ Y.X),
    Single = PrincipalMatch D y α ∧
    S = (Generic.tableStable B _ (B.packet y)).comp (Hecke.TestFunction.pullback β).toLinearMap ∧
    ∀ φ h, (D.gl y).matching (D.gl y).principal φ h →
      M (Hecke.TestFunction.pullback α.toHomeomorph φ) (Hecke.TestFunction.pullback β.symm h.val)) ∨
  (∃ (yp ym : Key K) (Q : CompositeData.{u,v,w,i,g,r,o,a} B yp ym)
      (α : X.X ≃ₜ* Q.glGroup.X) (β : (B.group yp).X × (B.group ym).X ≃ₜ Y.X),
    Single = CompositeMatch Q α ∧
    S = (Distribution.tensor (Generic.tableStable B _ (B.packet yp))
      (Generic.tableStable B _ (B.packet ym))).comp (Hecke.TestFunction.pullback β).toLinearMap ∧
    ∀ φ {k : ℕ} (hp : Fin k → B.S.ConnectedTest (B.P yp).group)
        (hm : Fin k → B.S.ConnectedTest (B.P ym).group), Q.Matches φ hp hm →
      M (Hecke.TestFunction.pullback α.toHomeomorph φ) (Hecke.TestFunction.pullback β.symm
        (∑ j, SchwartzBruhat.tensor (hp j).val (hm j).val)))

end MixedSingle

set_option maxHeartbeats 2200000 in
/-- The three geometric charts give the single comparison at an ordered cycle product. -/
def MixedSingleStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} (D : B.Transfers.{u,v,w,i,g,r,o,a})
    {ι : Type} [Fintype ι] [DecidableEq ι] (A R : ι → LocalGroup.{g})
    [∀ j, SecondCountableTopology (A j).X] [∀ j, SecondCountableTopology (R j).X]
    {Γ : ι → Type b} {η : ∀ j, (A j).X →* (A j).X}
    (O : LeviOrbitFamily.{0,g,d,b} Γ (fun j => (A j).haar) η)
    (E : LeviOrbitFamily.{0,g,d,b} Γ (fun j => (R j).haar) (fun j => MonoidHom.id (R j).X))
    (j : ι) (X : LocalGroup.{g}) (θ : X.X →* X.X) (n : ℕ) (α : (A j).X ≃ₜ* (Fin (n + 1) → X.X))
    (Single : SchwartzBruhat X.X → ℂ → Prop) (S : Distribution (R j).X),
    let β := fun γ r => (List.ofFn (α (O.point j γ r))).prod
    ∀ (shift : ∀ (x : (A j).X) (l : Fin n), α (η j x) l.castSucc = α x l.succ)
      (wrap : ∀ x, α (η j x) (Fin.last n) = θ (α x 0))
      (Z : ∀ γ r, LeviOrbitMeasure X.haar θ (β γ r)) (Δ : Γ j → X.X → ℂ),
      MeasurePreserving α (A j).haar (Measure.pi fun _ : Fin (n + 1) => X.haar) →
      (∀ γ r, (O.atPoint j γ r).center.IsHaarMeasure ∧ (Z γ r).center.IsHaarMeasure ∧
        MeasurePreserving (cyclicProductCentralizerEquiv α (η j) θ shift wrap (O.point j γ r))
          (O.atPoint j γ r).center (Z γ r).center ∧
        IsClosedEmbedding (twistedOrbitFunction θ (β γ r) id) ∧ O.weight j γ r = Δ γ (β γ r)) →
      MixedSingle.Chart.{u,v,w,i,g,r,o,a,z} D X (R j) Single S (fun f h => ∀ γ,
        (∑ r, Δ γ (β γ r) * twistedOrbitalIntegral θ (β γ r) (Z γ r).quotient f) = E.factorSum j γ h) →
      HasSingleTransfer O E j X.haar θ n α Single S

end Langlands.Endoscopy.Tempered
