import Langlands.Endoscopy.Tempered.GroupedTraceStatement
import Langlands.Endoscopy.Tempered.ParabolicShiftStatement

/-! # The residual correction for grouped tempered Levi models -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet PacketTable PacketTable.Transfers
open MeasureTheory HarmonicAnalysis BaseChange MixedLevi CoTempered GenericIntertwining Whittaker
open WhittakerRestriction InducedWhittaker TablePlace CoTempered.PairedExtension
open Parameter Parameter.LocalKind
open scoped Classical TensorProduct
universe u v w i g r o a l t d b j z q

namespace GroupedLevi
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K} (p : GroupedLevi B x)
    {X : LocalGroup.{g}} {gl : LocalGroup.Irr.{g,max g r} X}
    (M : Model B p.residual (B.group x) X gl) {θ : X.X ≃ₜ* X.X}
    (U : Extension θ.toMulEquiv (X.model gl).representation)
    (s : A (B.P p.residual).I) (ε : (B.group p.residual).X)

set_option maxHeartbeats 3500000 in
/-- Original operator on the pure lift, correction on the inducing forms,
and the original self-maps after the regular comparison at the corrected lift. -/
def Unshifted (N : Subgroup X.X) (ψ : N →* ℂˣ) (N₀ : Subgroup (B.group p.residual).X)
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
  let m : X.X × (B.group y).X := (1, ε)
  (∀ j, M.ActsBy (Q.toSupport j) (B.sign y j s • TensorProduct.map U.toLinearMap LinearMap.id)) ∧
  (∀ j (ω : functionals A₀ α (π j)), ω.val.comp ((π j m).comp (Z j).extension.toLinearMap) = ω.val) ∧
  ∀ [NonarchimedeanGroup (B.group x).X] [SecondCountableTopology (B.group x).X]
    [LocallyCompactSpace H.toSubgroup]
    [NonarchimedeanGroup H.toSubgroup] [(restrictedHaar (B.group x)).IsHaarMeasure]
    (Y : Subgroup (B.group x).X) (χ : Y →* ℂˣ) (hu : Y ≤ H.toSubgroup),
  InducedRestriction.Geometry M.P H Y χ A₀ α hu two →
  (∀ j, InducedRestriction.Smooth M.P H two (π j)) →
  (∀ j, InducedRestriction.ShiftChart.{g,max g r,d,b,j,z,q} m (Z j) H Y χ A₀ α two) →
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

set_option maxHeartbeats 3200000 in
/-- A common change of lift for every class, preserving the detecting test
criterion and returning the paired action to the original family. -/
def GroupedShiftStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K} (p : GroupedLevi B x)
    [NonarchimedeanGroup (B.group x).X] {X : LocalGroup.{g}} {gl : LocalGroup.Irr.{g,max g r} X}
    (M : Model B p.residual (B.group x) X gl) (θ : X.X ≃ₜ* X.X), M.Lifts θ.toMulEquiv 1 →
    let y := p.residual
    ∀ ε : (B.group y).X, (∃ n : ℕ, n ≠ 0 ∧ ε ^ n = 1) →
    let m : X.X × (B.group y).X := (1, ε)
    let π := PairedExtension.levi B y gl
    ∃ (w' : M.P.Lift) (R : ∀ c, ParabolicModel.Operator (π c) w'),
      let M' : Model B y (B.group x) X gl := { M with w := w', op := R }
      w'.rep = (M.P.lift m : (B.group x).X) * M.w.rep ∧ M'.Lifts θ.toMulEquiv ε ∧
      (∀ c, (R c).extension.toLinearMap = (π c m).comp (M.op c).extension.toLinearMap ∧
        (∀ f g, ((R c).normalized f).1.1 g = π c m⁻¹ (((M.op c).normalized f).1.1 g)) ∧
        (R c).selfMap = (M.op c).selfMap) ∧
      (∀ f h, M'.trace f (Hecke.TestFunction.leftTranslate ε⁻¹ h) = M.trace f h) ∧
      ∀ (U : Extension θ.toMulEquiv (X.model gl).representation) (s : A (B.P y).I),
        (∀ D : B.Transfers.{u,v,w,i,g,max g r,o,a},
          p.TestIdentity M (θ := θ) U s 1 D ↔ p.TestIdentity M' (θ := θ) U s ε D) ∧
        ∀ (N : Subgroup X.X) (ψ : N →* ℂˣ) (N₀ : Subgroup (B.group y).X) (ξ : N₀ →* ℂˣ),
          p.Source.{u,v,w,i,g,r,o,l,t} M' (θ := θ) U s ε N ψ N₀ ξ →
          p.Unshifted.{u,v,w,i,g,r,o,l,t,d,b,j,z,q} M (θ := θ) U s ε N ψ N₀ ξ

end Langlands.Endoscopy.Tempered
