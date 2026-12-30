import Langlands.Endoscopy.Tempered.MixedPacketActionStatement
import Langlands.Endoscopy.Tempered.InducedRestrictionTraceStatement
import Langlands.Endoscopy.Tempered.OrderedBlocksStatement

/-! # The connected source trace for a proper mixed induction -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet PacketTable PacketTable.Transfers
open MeasureTheory HarmonicAnalysis BaseChange MixedLevi CoTempered GenericIntertwining Whittaker
open WhittakerRestriction InducedWhittaker TablePlace
open scoped Classical TensorProduct
universe u v w i g r o a e b d q l t j₀ t₀ q₀

namespace MixedLevi

set_option maxHeartbeats 4000000 in
/-- Paired tensor transport, invariance on the inducing space and the resulting
Whittaker dimensions, fixed constituents and connected trace. -/
def InducedSource {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K} (p : B.ProperInduction x)
    (L : B.GeneralLinear) (s : A (B.P p.residual).I) (ε : (B.group p.residual).X)
    (N₀ : Subgroup (B.group p.residual).X) (ξ : N₀ →* ℂˣ)
    {P₀ : ParabolicModel (B.group x).X (p.Levi L)} {w : P₀.Lift}
    (T : ∀ c, ParabolicModel.Operator (p.inducing L c) w)
    (θ : p.GLProduct L ≃ₜ* p.GLProduct L) (U : Extension θ.toMulEquiv (p.glModel L))
    (N : Subgroup (p.GLProduct L)) (ψ : N →* ℂˣ) : Prop :=
    let y := p.residual
    let Q := B.packet y
    let two := decide (y.G = Index.splitEven 0)
    let k : ℕ := if two then 2 else 1
    let H := (B.group x).identity
    let π := fun j : Q.Occ => p.inducing L (Q.toSupport j)
    let Z := fun j : Q.Occ => T (Q.toSupport j)
    let A₀ := N.prod N₀
    let α := character ψ ξ
    (∀ j, (Z j).extension.toLinearMap = B.sign y j s • TensorProduct.map U.toLinearMap
      (((B.group p.residual).model (Q.toSupport j).val).representation ε)) ∧
    (∀ j (ω : functionals A₀ α (π j)), ω.val.comp (Z j).extension.toLinearMap = ω.val) ∧
    ∀ [NonarchimedeanGroup (B.group x).X] [LocallyCompactSpace H.toSubgroup]
      [NonarchimedeanGroup H.toSubgroup] [(restrictedHaar (B.group x)).IsHaarMeasure]
      (Y : Subgroup (B.group x).X) (χ : Y →* ℂˣ) (hu : Y ≤ H.toSubgroup),
    InducedRestriction.Geometry P₀ H Y χ A₀ α hu two →
    (∀ j, InducedRestriction.Smooth P₀ H two (π j)) →
    (∀ j, InducedRestriction.Comparison P₀ H Y χ A₀ α two (π j) (Z j)) →
    let R := fun j => P₀.ind (π j)
    let S := fun j => (Z j).selfMap
    let Y' := Y.subgroupOf H.toSubgroup
    let χ' := χ.comp (Subgroup.subgroupOfEquivOfLe hu).toMonoidHom
    ∀ (hR : ∀ j, IsAdmissible (R j)) (hS : ∀ j, IsAdmissible ((R j).comp H.toSubgroup.subtype))
      (Δ : ∀ j, Splitting.{g,max g r,l,t} ((R j).comp H.toSubgroup.subtype)),
    (∀ j a, Outer.AtMostOne Y' χ' ((Δ j).rep a)) →
    (∀ j, Module.finrank ℂ (functionals Y χ (R j)) =
      k * Module.finrank ℂ (functionals N₀ ξ (packetRep B y j))) ∧
    (∀ j (ℓ : functionals Y χ (R j)) f, ℓ.val (S j f) = ℓ.val f) ∧
    ConnectedTrace H.toSubgroup H.isOpen (B.group x).haar (restrictedHaar (B.group x))
      R hR hS S Δ Y' χ'

end MixedLevi

set_option maxHeartbeats 4800000 in
/-- Compute the residual and induced ranks and the actual paired trace on
connected tests for the mixed Levi operators in the ordinary equation. -/
def MixedInducedTraceStatement : Prop :=
  OrderedImageStatement.{u,v,w,i,g,max g r,o,a} → OrderedLiftingStatement.{u,v,w,i,g,max g r,o,a} →
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} (D : B.Transfers.{u,v,w,i,g,max g r,o,a}),
    B.TrivialEndpoint → ∀ {x : Key K} (p : B.ProperInduction x),
    B.Presents x → x.G.Tempered x.ψ → B.Presents p.residual →
    let y := p.residual
    let Q := B.packet y
    (∀ z : Key K, z.G = y.G → z.G.Smaller x.G → z.G.Tempered z.ψ →
      B.Paired z ∧ (B.packet z).MultiplicityFree ∧ D.ECR2 z) →
    ∀ (I : OrderedSwap.Reflections B) (s : A (B.P y).I),
    let ε := OrderedSwap.shift I y s
    ∀ (N₀ : Subgroup (B.group y).X) (ξ : N₀ →* ℂˣ),
    ResidualData.{u,v,w,i,g,r,o,a,j₀,t₀,q₀} B y D s ε N₀ ξ →
    (B.C.kind (B.P y).group ≠ .evenO → ∀ j, Outer.AtMostOne N₀ ξ (packetRep B y j)) →
    let two := decide (y.G = Index.splitEven 0)
    let k : ℕ := if two then 2 else 1
    let H := (B.group x).identity
    let m := H.toSubgroup.index
    let n := (B.group y).identity.toSubgroup.index
    (∑ j : Q.Occ, Module.finrank ℂ (functionals N₀ ξ (packetRep B y j))) = n ∧
    k * n = m ∧
    ∀ (L : B.GeneralLinear) [∀ j, SecondCountableTopology (L.points (p.gl j))]
      [SecondCountableTopology (B.group y).X]
      (P₀ : ParabolicModel (B.group x).X (p.Levi L)) (w : P₀.Lift)
      (T : ∀ c, ParabolicModel.Operator (p.inducing L c) w)
      (θ : p.GLProduct L ≃ₜ* p.GLProduct L),
    (∀ m, w.act m = (θ m.1, ε * m.2 * ε⁻¹)) →
    (∃ n : ℕ, 0 < n ∧ ∀ m, (⇑θ)^[n] m = m) →
    ∀ (U : Extension θ.toMulEquiv (p.glModel L))
      (Y₀ : D.OrderedCuts y s), OrderedResidual.Geometry Y₀ →
      let Φ := twistedDistribution (blocks p L).haar (p.glModel L) (p.glModel_admissible L)
        U.toLinearMap
      CycleComparison.{u,v,w,i,g,r,o,a,e,b,d,q} T ε Y₀ Φ →
    ∀ (N : Subgroup (p.GLProduct L)) (ψ : N →* ℂˣ),
    Module.finrank ℂ (functionals N ψ (p.glModel L)) = 1 →
    (∀ ℓ : functionals N ψ (p.glModel L), ℓ.val.comp U.toLinearMap = ℓ.val) →
    InducedSource.{u,v,w,i,g,r,o,l,t} p L s ε N₀ ξ T θ U N ψ

end Langlands.Endoscopy.Tempered
