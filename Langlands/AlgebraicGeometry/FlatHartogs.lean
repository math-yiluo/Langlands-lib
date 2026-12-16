import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! # Hartogs extension of morphisms from flat affine schemes -/

universe u

open AlgebraicGeometry CategoryTheory

namespace Langlands.AlgebraicGeometry

/-- Extension over a normal noetherian integral affine base, with the
codimension bound imposed only on that base. -/
def FlatHartogsStatement : Prop :=
  ∀ {S : Scheme.{u}} [IsAffine S] [IsIntegral S] [IsLocallyNoetherian S]
    [IsIntegrallyClosed Γ(S, ⊤)] (U : S.Opens),
    (∀ x : S, x ∉ U → 2 ≤ ringKrullDim (S.presheaf.stalk x)) →
    IsSchemeTheoreticallyDominant U.ι ∧ IsIso U.ι.appTop ∧
    ∀ (X Y : Over S) [IsAffine X.left] [Flat X.hom] [IsAffine Y.left],
      Function.Bijective ((Over.pullback U.ι).map : (X ⟶ Y) →
        ((Over.pullback U.ι).obj X ⟶ (Over.pullback U.ι).obj Y))

end Langlands.AlgebraicGeometry
