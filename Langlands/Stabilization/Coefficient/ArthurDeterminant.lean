import Langlands.Stabilization.Coefficient.FixedCoordinates
import Langlands.Stabilization.Coefficient.Determinant

/-! # The determinant factor for the fixed central torus -/

namespace Langlands.Stabilization.Coefficient

open Endoscopy.Data Endoscopy.Parameter

universe u

/-- The order of the components of the matrix subgroup κ and the determinant on the
quotient space. The integral splitting condition includes identity and inversion. -/
def ArthurDeterminantStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {F : Type} [Field F] [NumberField F]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {D : EndoscopicDatum L a}
    (A : GlobalData F D),
    let d := A.θ.toLinearMap - 1
    let r := kappaRestriction A.θ
    (∃ e : kappaG L ≃ₜ* Kappa A.θ,
      (∀ z, (A.G.eval.symm ((e z).val.comp A.G.splitMap.toAddMonoidHom.toMultiplicative)).val = z.val) ∧
      (r.comp e.toMonoidHom).ker = Subgroup.connectedComponentOfOne (kappaG L)) ∧
    0 < r.range.index ∧ 0 < j A ∧
    j A = (componentOrder (kappaG L) : ℚ) * r.range.index ∧
    (j A : ℝ) = quotientDet ℝ A.θ ∧
    (j A = componentOrder (kappaG L) ↔ Function.Surjective r) ∧
    ((A.θ = 1 ∨ Function.Injective d ∨ LinearMap.ker d ⊔ movingLattice A.θ = ⊤) →
      Function.Surjective r ∧ (∃ f : kappaG L →* torusFixed (movingTwist A.θ), Function.Surjective f ∧
        f.ker = Subgroup.connectedComponentOfOne (kappaG L)) ∧
      (componentOrder (kappaG L) : ℝ) = quotientDet ℝ A.θ)

end Langlands.Stabilization.Coefficient
