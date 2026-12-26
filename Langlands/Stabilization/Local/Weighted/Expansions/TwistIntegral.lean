import Langlands.Stabilization.Local.WeightedPadic.Phi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.GroupTheory.Index

/-! # The compact character sum and integration on the two twist axes -/

noncomputable section
open MeasureTheory

namespace Langlands.Stabilization.Local.Weighted.Expansions
open Spectral
open scoped Spectral

variable {V : Type} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}

/-- Model twist torus in quotient and fibre coordinates, together with the
compact character parameters for the quotient group of III.2.6. -/
structure TwistAxes (Λ : AddSubgroup V) where
  D : Type
  [group : CommGroup D]
  C : Subgroup D
  d : D
  volume : ℝ
  positive : 0 < volume
  extend : (C →* ℂˣ) → D →* ℂˣ
  restrict : ∀ κ (c : C), extend κ c.val = κ c
  Q : Type
  U : Type
  [mq : MeasurableSpace Q]
  [mu : MeasurableSpace U]
  dq : Measure Q
  du : Measure U
  dt : Measure (RealTorus Λ)
  [probQ : IsProbabilityMeasure dq]
  [probU : IsProbabilityMeasure du]
  [probT : IsProbabilityMeasure dt]
  [haar : dt.IsAddHaarMeasure]
  lift : Q → RealTorus Λ
  vertical : U → RealTorus Λ
  join : Q × U ≃ᵐ RealTorus Λ
  add : ∀ q u, join (q, u) = lift q + vertical u
  measure : MeasurePreserving join (dq.prod du) dt
  fibrePhase : U → ℂ

attribute [instance] TwistAxes.group TwistAxes.mq TwistAxes.mu TwistAxes.probQ
  TwistAxes.probU TwistAxes.probT TwistAxes.haar

namespace TwistAxes

variable (A : TwistAxes Λ)

abbrev Character := A.C →* ℂˣ

def coefficient (κ : A.Character) : ℂ := (A.extend κ A.d : ℂ)⁻¹

def average (v : A.Character → ℂ) : ℂ :=
  (A.volume : ℂ)⁻¹ * ∑ᶠ κ, A.coefficient κ * v κ

def model (x : Λ) (J : A.Character → RealTorus Λ → ℂ) (κ : A.Character) : ℂ :=
  WeightedPadic.heightCoefficient A.dt (J κ) x

def twisted (x : Λ) (W : A.Q → ℂ) : ℂ :=
  ∫ q, phase (-x) (A.lift q) * W q ∂A.dq

/-- Central covariance on a common level, the height relation in the
vertical direction and inversion at a fixed unramified parameter. -/
def Inversion (x : Λ) (W : A.Q → ℂ) (J : A.Character → RealTorus Λ → ℂ) : Prop :=
  (∃ N : Subgroup A.C, N.FiniteIndex ∧
    ∀ κ : A.Character, ∀ z ∈ N, ∀ t, (κ z : ℂ) * J κ t = J κ t) ∧
  (∀ κ, Integrable (fun t => phase (-x) t * J κ t) A.dt) ∧
  (∀ u, A.fibrePhase u = phase (-x) (A.vertical u)) ∧
  ∀ q, W q = A.average fun κ => ∫ u, A.fibrePhase u * J κ (A.lift q + A.vertical u) ∂A.du

end TwistAxes

/-- The sum in III.2.6(1) has finite support, and its value gives the
Fourier coefficient on the twisted height component. -/
def TwistIntegralStatement : Prop :=
  ∀ {V : Type} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}
    (A : TwistAxes Λ) (x : Λ) (W : A.Q → ℂ) (J : A.Character → RealTorus Λ → ℂ),
    A.Inversion x W J →
    (Function.support J).Finite ∧ (Function.support (A.model x J)).Finite ∧
    Integrable (fun q => phase (-x) (A.lift q) * W q) A.dq ∧
    A.twisted x W = A.average (A.model x J)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.TwistIntegralStatement
