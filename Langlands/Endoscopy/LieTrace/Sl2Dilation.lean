import Langlands.Endoscopy.Weighted.RationalLie
import Mathlib.Algebra.Lie.Sl2

/-! # Rational adjoint dilations of a triple -/

namespace Langlands.Endoscopy.LieTrace

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted.RationalLie
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
universe u

/-- A rational point simultaneously scales all integral weight vectors of
the semisimple element of the triple. -/
def Sl2DilationStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    {h z f : Space G}, IsSl2Triple h z f → ∀ t : Fˣ, ∃ g : rationalPoints G,
      ∀ (x : Space G) (m : ℤ), ⁅h, x⁆ = (m : F) • x → g • x = t.val ^ m • x

end Langlands.Endoscopy.LieTrace
