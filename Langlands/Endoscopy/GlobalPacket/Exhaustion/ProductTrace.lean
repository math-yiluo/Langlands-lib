import Langlands.Endoscopy.GlobalPacket.Exhaustion.RestrictedHilbert
import Langlands.Analysis.OperatorTraceFiniteCompression

/-! # Traces of restricted products with finite rank local factors -/

noncomputable section
set_option autoImplicit false
open Langlands.Analysis.OperatorIdeals
open scoped InnerProductSpace

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe w

namespace UnitaryFactors.Product
variable {A I : Type} [Group A] [TopologicalSpace A] {P : UnitaryFactors.{w} A I}

/-- Elementary coefficients factor over arbitrarily large finite sets, with
the reference vectors at the omitted places. -/
def Factors (R : P.Product) (B : R.V →L[ℂ] R.V) (L : ∀ i, P.H i →L[ℂ] P.H i) : Prop :=
  ∀ (x y : P.Family) (S : Finset I), ∃ T : Finset I, S ⊆ T ∧
    (∀ i ∉ T, x.val i = P.unit i) ∧ (∀ i ∉ T, y.val i = P.unit i) ∧
    ⟪R.vec x, B (R.vec y)⟫_ℂ = ∏ i ∈ T, ⟪x.val i, L i (y.val i)⟫_ℂ

end UnitaryFactors.Product

/-- An omitted zero factor kills the action. Reference projections outside the
specified finite set give the product of local traces. -/
def ProductTraceStatement : Prop :=
  ∀ {A I : Type} [Group A] [TopologicalSpace A] {P : UnitaryFactors.{w} A I}
    (R : P.Product) (B : R.V →L[ℂ] R.V) (L : ∀ i, P.H i →L[ℂ] P.H i),
    R.Factors B L →
    ((∃ i, L i = 0) → B = 0) ∧
    ∀ T : Finset I, (∀ i ∈ T, FiniteDimensional ℂ (LinearMap.range (L i).toLinearMap)) →
      (∀ i ∉ T, ∀ x, L i x = ⟪P.unit i, x⟫_ℂ • P.unit i) →
      IsTraceClass B ∧ operatorTrace B = ∏ i ∈ T, operatorTrace (L i)

end Langlands.Endoscopy.GlobalPacket.Exhaustion
