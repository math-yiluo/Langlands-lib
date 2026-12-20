import Langlands.Stabilization.Coefficient.Delta
import Langlands.Stabilization.Coefficient.Outer

/-! # Components of automorphisms and the central lifting index -/

namespace Langlands.Stabilization.Coefficient

open Endoscopy.Data Endoscopy.Parameter

universe u

/-- Component and outer orders in the two exact sequences of automorphisms. -/
def AutomorphismIndicesStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {F : Type} [Field F] [NumberField F]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {D : EndoscopicDatum L a}
    (_ : GlobalData F D),
    L.toMatrixLGroup.IsReductiveModel → HasDiagonalCartan D.dual →
    let R := D.dual ⊔ neutral (fixedG L)
    let B := D.dual ⊔ fixedG L
    (∀ z ∈ center L.toMatrixLGroup, z ∈ centralLifts D ↔
      ∀ x ∈ D.group, x.1 * z * x.1⁻¹ * z⁻¹ ∈ D.dual) ∧
    (∀ x : D.aut, (QuotientGroup.mk' (D.dual.subgroupOf D.aut)) x ∈
      Subgroup.connectedComponentOfOne D.AutModDual ↔ x.val ∈ R) ∧
    componentOrder D.AutModDual = R.relIndex D.aut ∧
    componentOrder (centralQuotient D) = R.relIndex D.outKernel ∧
    componentOrder D.AutModDual = componentOrder (centralQuotient D) * Nat.card D.Out ∧
    componentOrder D.AutModDual = R.relIndex B * barredAutOrder D ∧
    barredAutOrder D = centralDefect D * Nat.card D.Out ∧
    0 < componentOrder D.AutModDual ∧ 0 < componentOrder (centralQuotient D) ∧
    0 < barredAutOrder D ∧ 0 < centralDefect D ∧ Finite D.Out

end Langlands.Stabilization.Coefficient
