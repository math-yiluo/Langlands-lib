import Langlands.Endoscopy.Generic.PairingPoint
import Langlands.Endoscopy.Generic.RootProductPhase
import Langlands.Endoscopy.SimultaneousTransfer.FactorVariation
import Langlands.Endoscopy.Tempered.WhittakerProductStatement

/-! # Relative and absolute factors in root and pairing coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open SimultaneousTransfer Tempered.DirectProduct
universe u v w

/-- A varying pairing in the sense of `PairingTerm.Variation`, with a marked point. -/
structure PairingChart (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] where
  T : Type v
  [topology : TopologicalSpace T]
  q : T → PairingTerm F
  a : T
  variation : PairingTerm.Variation q a

attribute [instance] PairingChart.topology

namespace PairingChart
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (Q : PairingChart.{u,v} F)

/-- Identify a pairing by adjoint maps and boundaries at a nearby parameter. -/
def Displays (V : ∀ P : PairingChart.{u,v} F, Set P.T) (p : PairingTerm F) : Prop :=
  ∃ t ∈ V Q, Bifactor.PairingRestriction (Q.q t) p

def value : ℂˣ := (Q.q Q.a).deltaImp

def Liftable : Prop :=
  let p := Q.q Q.a
  RegularPointLift p.X p.geometric ∨ RegularPointLift p.Y p.dual

end PairingChart

/-- The neighborhoods depend only on each chart. The relative scalar is fixed
at one reference pair. In the absolute formula the local constant is explicit. -/
def BifactorDescentStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] [CharZero F],
    ∃ (U : ∀ C : RootChart F, Set C.K) (V : ∀ Q : PairingChart.{u,v} F, Set Q.T),
      (∀ C, IsOpen (U C) ∧ 0 ∈ U C) ∧
      (∀ Q, IsOpen (V Q) ∧ Q.a ∈ V Q ∧
        (∀ p, Q.Displays V p → p.deltaImp = Q.value) ∧
        (Q.Liftable → ‖(Q.value : ℂ)‖ = 1)) ∧
      (∀ {D : Type w} (B : Bifactor F D) (Δ : D → ℂˣ) (o : D)
          (M₀ : RootCoordinates (B.roots o)), B.IsFactor Δ → ‖(Δ o : ℂ)‖ = 1 →
          M₀.Compatible → (∀ j, ProperSpace (M₀.chart j).K) →
          let c := Δ o * (B.roots o).deltaII⁻¹
          ‖(c : ℂ)‖ = 1 ∧
          ∀ (x : D) (M : RootCoordinates (B.roots x)) (t : Fˣ) (Q : PairingChart.{u,v} F),
            M.Displays U t → Q.Displays V (B.cycles x o) →
            ∃ h : M.Regular, Δ x = c * (M.product h * Q.value) ∧
              ((∀ j, ProperSpace (M.chart j).K) → Q.Liftable →
                ‖(↑(M.product h * Q.value) : ℂ)‖ = 1)) ∧
      ∀ (p : Pieces F) (ε : Epsilon F) (d : WhittakerData F)
        (M : RootCoordinates p.roots) (t : Fˣ) (I J : PairingChart.{u,v} F),
        M.Displays U t → I.Displays V p.splitting → J.Displays V p.inv →
        ∃ h : M.Regular, let L := M.product h * I.value * J.value
          p.reduced ε d = ε.value d.character * L ∧
          p.absolute ε d = (ε.value d.character : ℂ) * L * (p.sourceLie.root / p.targetLie.root) ∧
          ((∀ j, ProperSpace (M.chart j).K) → I.Liftable → J.Liftable → ‖(L : ℂ)‖ = 1)

end Langlands.Endoscopy.Generic
