import Langlands.Endoscopy.Tempered.ParabolicShiftStatement
import Langlands.Endoscopy.Tempered.MixedInducedTraceStatement

/-! # A pure block lift and its residual correction -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet PacketTable PacketTable.Transfers
open MeasureTheory HarmonicAnalysis BaseChange MixedLevi CoTempered GenericIntertwining Whittaker
open WhittakerRestriction InducedWhittaker TablePlace
open scoped Classical TensorProduct
universe u v w i g r o a e b d q l t j₀ t₀ q₀ d₁ b₁ l₁ z₁ o₁

set_option maxHeartbeats 4400000 in
/-- Recover the extension at the original lift and compute its connected
trace using the full transfer there and charts for its normalized factor. -/
def MixedLiftTraceStatement : Prop :=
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
      [NonarchimedeanGroup (B.group x).X]
      (P₀ : ParabolicModel (B.group x).X (p.Levi L)) (w : P₀.Lift)
      (T : ∀ c, ParabolicModel.Operator (p.inducing L c) w)
      (θ : p.GLProduct L ≃ₜ* p.GLProduct L),
    (∀ m, w.act m = (θ m.1, m.2)) →
    (∃ n : ℕ, 0 < n ∧ ∀ m, (⇑θ)^[n] m = m) →
    ∀ (U : Extension θ.toMulEquiv (p.glModel L))
      (Y₀ : D.OrderedCuts y s), OrderedResidual.Geometry Y₀ →
      let Φ := twistedDistribution (blocks p L).haar (p.glModel L) (p.glModel_admissible L)
        U.toLinearMap
      CycleComparison.{u,v,w,i,g,r,o,a,e,b,d,q} T 1 Y₀ Φ →
    ∀ (N : Subgroup (p.GLProduct L)) (ψ : N →* ℂˣ),
    Module.finrank ℂ (functionals N ψ (p.glModel L)) = 1 →
    (∀ ℓ : functionals N ψ (p.glModel L), ℓ.val.comp U.toLinearMap = ℓ.val) →
    let π := fun j : Q.Occ => p.inducing L (Q.toSupport j)
    let Z := fun j : Q.Occ => T (Q.toSupport j)
    let A₀ := N.prod N₀
    let α := character ψ ξ
    let a : p.Levi L := (1, ε)
    (∀ j, (Z j).extension.toLinearMap = B.sign y j s •
      TensorProduct.map U.toLinearMap (LinearMap.id (R := ℂ))) ∧
    (∀ j (ω : functionals A₀ α (π j)),
      ω.val.comp ((π j a).comp (Z j).extension.toLinearMap) = ω.val) ∧
    ∀ [SecondCountableTopology (B.group x).X]
      [LocallyCompactSpace H.toSubgroup]
      [NonarchimedeanGroup H.toSubgroup] [(restrictedHaar (B.group x)).IsHaarMeasure]
      (Y : Subgroup (B.group x).X) (χ : Y →* ℂˣ) (hu : Y ≤ H.toSubgroup),
    InducedRestriction.Geometry P₀ H Y χ A₀ α hu two →
    (∀ j, InducedRestriction.Smooth P₀ H two (π j)) →
    (∀ j, InducedRestriction.ShiftChart.{g,max g r,d₁,b₁,l₁,z₁,o₁} a (Z j) H Y χ A₀ α two) →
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

end Langlands.Endoscopy.Tempered
