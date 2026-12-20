import Langlands.Stabilization.Coefficient.Global
import Langlands.Endoscopy.Data.Doubling

/-! # Matrix coordinates for simple twisted examples -/

noncomputable section

namespace Langlands.Stabilization.Coefficient

open Endoscopy.Parameter Endoscopy.Generic Endoscopy.Data

/-- A matrix extension in a specified dimension, doubled to implement its involution.
The endoscopic extension is the full fixed subgroup, with trivial cocycle. -/
structure SimpleTwist (W : Type*) [Group W] [TopologicalSpace W] (n : ℕ) where
  base : Subgroup (ComplexGL n × W)
  connected : IsConnected ((fun g => (g, (1 : W))) ⁻¹' (base : Set (ComplexGL n × W)))
  θ : ComplexGL n ≃* ComplexGL n
  continuous : Continuous θ
  involutive : Function.Involutive θ
  stable : ∀ x ∈ base, (θ x.1, x.2) ∈ base
  D : EndoscopicDatum (Doubling.double (⟨n, base, connected⟩ : MatrixLGroup W) θ
    continuous involutive stable) 1
  element : D.s = Doubling.swap n
  trivial : D.cocycle = 1
  fixed : ∀ g w, (g,w) ∈ D.group ↔
    ∃ x, (x,w) ∈ base ∧ θ x = x ∧ Doubling.graph θ x = g

variable {W : Type*} [Group W] [TopologicalSpace W] {n : ℕ} (R : SimpleTwist W n)

/-- The twisted ambient group used by `R.D`. -/
abbrev SimpleTwist.L : TwistedMatrixLGroup W :=
  Doubling.double (⟨n, R.base, R.connected⟩ : MatrixLGroup W) R.θ
    R.continuous R.involutive R.stable

/-- The fixed centres, outer action and connected quotients for the examples. -/
def SimpleGeometry : Prop :=
  R.D.IsElliptic ∧ ConnectedSpace (fixedG R.L) ∧
    fixedH R.D = kappaG R.L ∧ fixedH R.D = overlap R.D ∧
    R.D.aut = R.D.dual ⊔ fixedG R.L ∧ R.D.outKernel = R.D.aut ∧
    ConnectedSpace R.D.AutModDual ∧ ConnectedSpace (centralQuotient R.D)

/-- Numerical evaluations for the twisted examples, with both determinant conventions. -/
def SimpleValues {F : Type} [Field F] [NumberField F] (A : GlobalData F R.D) : Prop :=
  A.G.kernelOrder = 1 ∧ A.H.kernelOrder = 1 ∧ A.G.tau = 1 ∧ A.H.tau = 2 ∧
    j A = 2 ∧ k A = 1 ∧ componentOrder (kappaG R.L) = 2 ∧
    barredCentreOrder R.D = 1 ∧ Nat.card R.D.Out = 1 ∧ delta R.D = 1 ∧
    mwCoefficient A = 1 / 2 ∧ arthurCoefficient A = 1 / 2 ∧ ksCoefficient A = 1

end Langlands.Stabilization.Coefficient
