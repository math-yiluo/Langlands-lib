import Langlands.Endoscopy.Tempered.GroupedActionStatement
import Langlands.Endoscopy.Tempered.MixedInducedTraceStatement

/-! # The connected trace of the grouped tempered induction -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet PacketTable PacketTable.Transfers
open MeasureTheory HarmonicAnalysis BaseChange MixedLevi CoTempered GenericIntertwining Whittaker
open WhittakerRestriction InducedWhittaker TablePlace CoTempered.PairedExtension
open Parameter Parameter.LocalKind
open scoped Classical TensorProduct
universe u v w i g r o a h l t j₀ t₀ q₀

namespace GroupedLevi
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K} (p : GroupedLevi B x)
    {X : LocalGroup.{g}} {gl : LocalGroup.Irr.{g,max g r} X}
    (M : Model B p.residual (B.group x) X gl) {θ : X.X ≃ₜ* X.X}
    (U : Extension θ.toMulEquiv (X.model gl).representation)
    (s : A (B.P p.residual).I) (ε : (B.group p.residual).X)

/-- Comparison at a single detecting GL test. On an even residual row one
may use finite periods instead of vanishing on the other component. -/
def TestIdentity (D : B.Transfers.{u,v,w,i,g,max g r,o,a}) : Prop :=
  let y := p.residual
  let Φ := twistedDistribution X.haar (X.model gl).representation gl.property U.toLinearMap
  let L := fun f h => M.trace f (Hecke.TestFunction.leftTranslate ε⁻¹ h)
  ∃ f, Φ f ≠ 0 ∧
    (∀ h, B.S.Support (B.P y) s h →
      ∃ (n : ℕ) (k : Fin n → (D.E y s).Tests), ECR.Parabolic.MatchesSum (D.E y s) h k ∧
        (n ≠ 1 → ECR.Parabolic.TensorRelation (B.packet y) (D.E y s) n) ∧
        L f h = Φ f * ∑ j, (D.E y s).value (k j)) ∧
    (B.C.kind (B.P y).group = .evenO →
      (∀ h, B.S.OnComponent ((B.P y).family.det s + 1) h → L f h = 0) ∨
      ((∃ n : ℕ, 0 < n ∧ ∀ m, (⇑θ)^[n] m = m) ∧
        ∀ c, ∃ n : ℕ, 0 < n ∧ (M.op c).extension.toLinearMap ^ n = 1))

set_option maxHeartbeats 3400000 in
/-- Inducing and induced assertions for the same model, before and after
restriction to the identity subgroup. -/
def Source (N : Subgroup X.X) (ψ : N →* ℂˣ) (N₀ : Subgroup (B.group p.residual).X)
    (ξ : N₀ →* ℂˣ) : Prop :=
  let y := p.residual
  let Q := B.packet y
  let two := decide (y.G = Index.splitEven 0)
  let k : ℕ := if two then 2 else 1
  let H := (B.group x).identity
  let π := fun j : Q.Occ => PairedExtension.levi B y gl (Q.toSupport j)
  let Z := fun j : Q.Occ => M.op (Q.toSupport j)
  let A₀ := N.prod N₀
  let α := character ψ ξ
  (∀ j, M.ActsBy (Q.toSupport j) (B.sign y j s • TensorProduct.map U.toLinearMap
    (((B.group y).model (Q.toSupport j).val).representation ε))) ∧
  (∀ j (ω : functionals A₀ α (π j)), ω.val.comp (Z j).extension.toLinearMap = ω.val) ∧
  ∀ [NonarchimedeanGroup (B.group x).X] [LocallyCompactSpace H.toSubgroup]
    [NonarchimedeanGroup H.toSubgroup] [(restrictedHaar (B.group x)).IsHaarMeasure]
    (Y : Subgroup (B.group x).X) (χ : Y →* ℂˣ) (hu : Y ≤ H.toSubgroup),
  InducedRestriction.Geometry M.P H Y χ A₀ α hu two →
  (∀ j, InducedRestriction.Smooth M.P H two (π j)) →
  (∀ j, InducedRestriction.Comparison M.P H Y χ A₀ α two (π j) (Z j)) →
  let R := fun j => M.P.ind (π j)
  let S := fun j => (Z j).selfMap
  let Y' := Y.subgroupOf H.toSubgroup
  let χ' := χ.comp (Subgroup.subgroupOfEquivOfLe hu).toMonoidHom
  ∀ (hR : ∀ j, IsAdmissible (R j)) (hS : ∀ j, IsAdmissible ((R j).comp H.toSubgroup.subtype))
    (Δ : ∀ j, Splitting.{g,max g r,l,t} ((R j).comp H.toSubgroup.subtype)),
  (∀ j b, Outer.AtMostOne Y' χ' ((Δ j).rep b)) →
  (∀ j, Module.finrank ℂ (functionals Y χ (R j)) =
    k * Module.finrank ℂ (functionals N₀ ξ (packetRep B y j))) ∧
  (∀ j (ℓ : functionals Y χ (R j)) f, ℓ.val (S j f) = ℓ.val f) ∧
  ConnectedTrace H.toSubgroup H.isOpen (B.group x).haar (restrictedHaar (B.group x))
    R hR hS S Δ Y' χ'

end GroupedLevi

set_option maxHeartbeats 3600000 in
/-- The residual rank sum and the exact index normalization for a grouped
induction, including a split zero residual group. -/
def GroupedTraceStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} (D : B.Transfers.{u,v,w,i,g,max g r,o,a}),
    B.TrivialEndpoint → ∀ {x : Key K} (p : GroupedLevi B x)
    {V : Type h} [Group V] [TopologicalSpace V]
    {τ : ∀ b, ARep nonarchimedean V (B.C.dim b)} (_C : B.TensorCatalog τ)
    (_A : PacketCoordinates B), B.Presents x → B.Presents p.residual → x.G.Tempered x.ψ →
    let y := p.residual
    let Q := B.packet y
    (∀ z : Key K, z.G = y.G → z.G.Smaller x.G → z.G.Tempered z.ψ →
      B.Paired z ∧ (B.packet z).MultiplicityFree ∧ D.ECR2 z) →
    ∀ (I : OrderedSwap.Reflections B) (s : A (B.P y).I),
    let ε := OrderedSwap.shift I y s
    ∀ (N₀ : Subgroup (B.group y).X) (ξ : N₀ →* ℂˣ),
    ResidualData.{u,v,w,i,g,r,o,a,j₀,t₀,q₀} B y D s ε N₀ ξ →
    (B.C.kind (B.P y).group ≠ .evenO → ∀ j, Outer.AtMostOne N₀ ξ (packetRep B y j)) →
    let k : ℕ := if decide (y.G = Index.splitEven 0) then 2 else 1
    let m := (B.group x).identity.toSubgroup.index
    let n := (B.group y).identity.toSubgroup.index
    Nonempty Q.Occ ∧ ResidualNatural B y s ε ∧
    (∀ j (ℓ : functionals N₀ ξ (packetRep B y j)),
      ℓ.val.comp (B.sign y j s • packetRep B y j ε) = ℓ.val) ∧
    (∑ j : Q.Occ, Module.finrank ℂ (functionals N₀ ξ (packetRep B y j))) = n ∧ k * n = m ∧
    ∀ {X : LocalGroup.{g}} {gl : LocalGroup.Irr.{g,max g r} X}
      (M : Model B y (B.group x) X gl) (θ : X.X ≃ₜ* X.X), M.Lifts θ.toMulEquiv ε →
      Nonempty (Extension θ.toMulEquiv (X.model gl).representation) ∧
      ∀ (U : Extension θ.toMulEquiv (X.model gl).representation),
        p.TestIdentity M (θ := θ) U s ε D →
      ∀ (N : Subgroup X.X) (ψ : N →* ℂˣ),
        Module.finrank ℂ (functionals N ψ (X.model gl).representation) = 1 →
        (∀ ℓ : functionals N ψ (X.model gl).representation, ℓ.val.comp U.toLinearMap = ℓ.val) →
        p.Source.{u,v,w,i,g,r,o,l,t} M (θ := θ) U s ε N ψ N₀ ξ

end Langlands.Endoscopy.Tempered

