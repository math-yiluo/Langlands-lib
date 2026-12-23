import Langlands.Endoscopy.CoTempered.LeviCycles
import Langlands.Endoscopy.Classification.ProperInduction
import Langlands.Endoscopy.Classification.SignedActionApplication
import Langlands.Endoscopy.Generic.TableInduction
import Langlands.BaseChange.CyclicInductionTwistLiftProof

/-! # The one-group character transfer for a signed cycle -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet HarmonicAnalysis BaseChange Tempered MeasureTheory
open TraceFormula QuotientIntegration
open _root_.Topology
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace
open scoped Classical
universe u v k i g r o a d b

namespace OrderedSingle
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,k,i,g,r,o} K} (D : B.Transfers.{u,v,k,i,g,r,o,a})
    {x : Key K} {p : B.Presentation x} {L : B.GeneralLinear}
    {θ : ∀ b, MulAut (L.points b)} (P : L.Sources p θ)

/-- Identify geometric matches on one factor. The untwisted comparison is
transport of the ordinary representation. In the twisted comparison the
extension is specified only on images of the standard projection. -/
def Chart (j : Fin p.t) (ε : ZMod 2) (Y : LocalGroup.{g}) (S : Distribution Y.X)
    (M : SchwartzBruhat (L.points (p.gl j)) → SchwartzBruhat Y.X → Prop) : Prop :=
  let b := p.gl j
  let Z := P b ⟨j, rfl⟩
  let μ := (L.group (B.C.dim b)).haar
  (ε = 0 ∧ ∃ (α : L.points b ≃ₜ* Y.X) (c : Y.Irr.{g,r}),
    μ.map α = Y.haar ∧ Nonempty ((L.factor b).representation.Equiv
      ((Y.model c).representation.comp α.toMonoidHom)) ∧ S = Y.theta c ∧
      ∀ f, M f (Hecke.TestFunction.pullback α.symm.toHomeomorph f)) ∨
  (ε ≠ 0 ∧ ∃ (y : Key K) (α : L.points b ≃ₜ* (D.gl y).glGroup.X)
      (χ : (D.gl y).glGroup.X →* ℂˣ) (hc : IsLocallyConstant fun z => (χ z : ℂ))
      (E : (L.factor b).representation.Equiv
        ((twist χ ((D.gl y).glGroup.model (D.gl y).rep).representation).comp α.toMonoidHom))
      (β : (B.group y).X ≃ₜ Y.X),
    PairedExtension.BlockImage B b y.G y.field_eq y.ψ ∧
    μ.map α = (D.gl y).glGroup.haar ∧ (∀ z, α (θ b z) = (D.gl y).twist (α z)) ∧
    (∀ v, (D.gl y).extension (E (Z.q v)) = E (Z.q (Z.twist.op v))) ∧
    S = (Generic.tableStable B _ (B.packet y)).comp (Hecke.TestFunction.pullback β).toLinearMap ∧
    (∀ φ, ∃ h, (D.gl y).matching (D.gl y).principal φ h) ∧
    ∀ f h, (D.gl y).matching (D.gl y).principal
      (schwartzBruhatWeight (fun z => (χ z : ℂ)) hc (Hecke.TestFunction.pullback α.symm.toHomeomorph f)) h →
      M f (Hecke.TestFunction.pullback β.symm h.val))

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    (X Y : ι → LocalGroup.{g}) [∀ i, SecondCountableTopology (X i).X]
    [∀ i, SecondCountableTopology (Y i).X] {Γ : ι → Type b}
    {η : ∀ i, (X i).X →* (X i).X}
    (O : LeviOrbitFamily.{0,g,d,b} Γ (fun i => (X i).haar) η)
    (E : LeviOrbitFamily.{0,g,d,b} Γ (fun i => (Y i).haar) (fun i => MonoidHom.id (Y i).X))

/-- The orbit measures, weights and geometric comparison at the ordered
product of a cycle. No equality of spectral values is imposed. -/
def Geometry (i : ι) (j : Fin p.t) (ε : ZMod 2) (n : ℕ)
    (α : (X i).X ≃ₜ* (Fin (n + 1) → L.points (p.gl j))) (S : Distribution (Y i).X) : Prop :=
  let b := p.gl j
  let μ := (L.group (B.C.dim b)).haar
  let τ := if ε = 0 then MonoidHom.id (L.points b) else (θ b).toMonoidHom
  let β := fun γ r => (List.ofFn (α (O.point i γ r))).prod
  ∃ (shift : ∀ (x : (X i).X) (j : Fin n), α (η i x) j.castSucc = α x j.succ)
    (wrap : ∀ x, α (η i x) (Fin.last n) = τ (α x 0))
    (Z : ∀ γ r, LeviOrbitMeasure μ τ (β γ r)) (Δ : Γ i → L.points b → ℂ),
    MeasurePreserving α (X i).haar (Measure.pi fun _ : Fin (n + 1) => μ) ∧
    (∀ γ r, (O.atPoint i γ r).center.IsHaarMeasure ∧ (Z γ r).center.IsHaarMeasure ∧
      MeasurePreserving (cyclicProductCentralizerEquiv α (η i) τ shift wrap (O.point i γ r))
        (O.atPoint i γ r).center (Z γ r).center ∧
      IsClosedEmbedding (twistedOrbitFunction τ (β γ r) id) ∧ O.weight i γ r = Δ γ (β γ r)) ∧
    Chart D P j ε (Y i) S (fun f h => ∀ γ,
      (∑ r, Δ γ (β γ r) * twistedOrbitalIntegral τ (β γ r) (Z γ r).quotient f) = E.factorSum i γ h)

end OrderedSingle

set_option maxHeartbeats 2400000 in
/-- Supply the spectral part of single transfer for each descended twist.
Only smaller-degree ECR1 is used from the packet input. -/
def OrderedSingleStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] (A : LocalSystem.{u,v,k,i,g,r,o,a} W)
    (G : Index (Quadratic W)), A.PacketInput G →
    ∀ {K : Option (Quadratic W)} {x : Key K}, x.G.degree ≤ G.degree →
    ∀ {p : (A.table K).Presentation x} {L : (A.table K).GeneralLinear}
      {θ : ∀ b, MulAut (L.points b)} (P : L.Sources p θ) (U : L.Twists p),
      L.Descends p θ P U → ∀ (j : Fin p.t) (ε : ZMod 2),
      (∀ (Y : LocalGroup.{g}) (S : Distribution Y.X) M,
        OrderedSingle.Chart (A.transfer K) P j ε Y S M →
        ∀ f z, LeviCycles.single U (p.gl j) ε f z → ∃ h, M f h ∧ S h = z) ∧
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
        (X Y : ι → LocalGroup.{g}) [∀ i, SecondCountableTopology (X i).X]
        [∀ i, SecondCountableTopology (Y i).X] {Γ : ι → Type b}
        {η : ∀ i, (X i).X →* (X i).X}
        (O : LeviOrbitFamily.{0,g,d,b} Γ (fun i => (X i).haar) η)
        (E : LeviOrbitFamily.{0,g,d,b} Γ (fun i => (Y i).haar) (fun i => MonoidHom.id (Y i).X))
        (i : ι) (n : ℕ) (α : (X i).X ≃ₜ* (Fin (n + 1) → L.points (p.gl j))) (S : Distribution (Y i).X),
        OrderedSingle.Geometry (A.transfer K) P X Y O E i j ε n α S →
        HasSingleTransfer O E i (L.group ((A.table K).C.dim (p.gl j))).haar
          (LeviCycles.wrap U (p.gl j) ε) n α (LeviCycles.single U (p.gl j) ε) S

end Langlands.Endoscopy.CoTempered
