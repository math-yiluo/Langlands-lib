import Langlands.AbelianScheme.CurveAlbanese
import Langlands.AbelianScheme.MinimalRegularModel
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! # Existence of minimal regular models of curves over a discrete valuation ring -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- Existence of minimal models (Stacks Project, Semistable Reduction, Proposition 8.6,
tag 0C2W). Let `R` be a discrete valuation ring with fraction field `K` and let
`c : C ⟶ Spec K` be a smooth proper geometrically connected curve. Then `C` has a minimal
regular model over `R`: a regular proper flat `x : X ⟶ Spec R` with `C` as generic fibre
such that every morphism of models from `X` to a regular proper model of `C` is an
isomorphism. -/
def MinimalRegularModelExistenceStatement : Prop :=
  ∀ (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (C : Scheme.{u}) (c : C ⟶ Spec (.of K)),
    IsSmoothProperCurve c →
      ∃ (X : Scheme.{u}) (x : X ⟶ Spec (.of R)) (i : C ⟶ X), IsMinimalRegularModel c x i

end Langlands.AbelianScheme
