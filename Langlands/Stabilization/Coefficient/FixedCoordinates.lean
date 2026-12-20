import Langlands.Stabilization.Coefficient.Global
import Langlands.Stabilization.Coefficient.Kappa
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! # Evaluation on the fixed centres and on Arthur's subgroup -/

namespace Langlands.Stabilization.Coefficient

open Endoscopy.Data Endoscopy.Parameter Endoscopy.LocalDuality Multiplicative

universe u

/-- The matrix fixed centres and their component orders in lattice coordinates. -/
def FixedCoordinatesStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {F : Type} [Field F] [NumberField F]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {D : EndoscopicDatum L a}
    (A : GlobalData F D),
    (∃ e : fixedG L ≃ₜ* fixedDual A.G.ρ, ∀ z, (A.G.eval.symm (e z).val).val = z.val) ∧
    (∃ e : fixedH D ≃ₜ* fixedDual A.H.ρ, ∀ z, (A.H.eval.symm (e z).val).val = z.val) ∧
    (∃ e : kappaG L ≃ₜ* Kappa A.θ, ∀ z,
      (A.G.eval.symm ((e z).val.comp A.G.splitMap.toAddMonoidHom.toMultiplicative)).val = z.val) ∧
    componentOrder (fixedG L) = Nat.card (Components A.G.ρ) ∧
    componentOrder (fixedH D) = Nat.card (Components A.H.ρ) ∧
    componentOrder (kappaG L) = Nat.card (Components (twistPowers A.θ)) ∧
    0 < componentOrder (fixedG L) ∧ 0 < componentOrder (fixedH D) ∧ 0 < componentOrder (kappaG L)

end Langlands.Stabilization.Coefficient
