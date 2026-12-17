import Langlands.GroupScheme.Loop
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Integral families joining positive loops -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme.Loop

/-- Two positive loops on a smooth affine group with connected special fibre are
specializations of a single positive loop over an integral finite type parameter scheme. -/
def PositiveInterpolationStatement : Prop :=
  ∀ {K : Type u} [Field K]
    (G : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K)))))
    [Smooth G.X.hom] [IsAffineHom G.X.hom],
    letI : Algebra (PowerSeries K) K := PowerSeries.constantCoeff.toAlgebra
    ConnectedSpace ((baseChange (Spec.algebraMap (PowerSeries K) K)).obj G).X.left →
    let A := CommAlgCat.of (CommRingCat.of K) K
    ∀ x y : (positive G).obj A,
    ∃ B : CommAlgCat.{u} K, Algebra.FiniteType K B ∧ IsDomain B ∧
    ∃ (p q : B ⟶ A) (z : (positive G).obj B),
      (positive G).map p z = x ∧ (positive G).map q z = y

end Langlands.GroupScheme.Loop
