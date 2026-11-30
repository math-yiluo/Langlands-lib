import Langlands.AlgebraicGeometry.Picard.Ample
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Geometric connectedness of the support of an effective ample divisor -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.AlgebraicGeometry.Picard

/-- The support of an effective ample divisor on a smooth proper geometrically connected
scheme of dimension at least two over a field is geometrically connected. Let `k` be a field,
`q : W ⟶ Spec k` smooth of relative dimension `d + 2`, proper and geometrically connected,
`M` an ample line bundle on `W`, `t` a global section of `M ^ n` with `n ≥ 1`, and
`j : Y ⟶ W` a closed immersion whose image is the vanishing locus of `t` (the complement of
the generation locus `W_t`). Then `j ≫ q` is geometrically connected. -/
def AmpleDivisorGeometricallyConnectedStatement : Prop :=
  ∀ (k : Type u) [Field k] (W Y : Scheme.{u}) (q : W ⟶ Spec (.of k)) (j : Y ⟶ W) (d : ℕ),
    SmoothOfRelativeDimension (d + 2) q → IsProper q → GeometricallyConnected q →
      ∀ M : LineBundle W, M.IsAmple → ∀ (n : ℕ), 1 ≤ n → ∀ t : M.powSections n,
        IsClosedImmersion j → Set.range j = (M.sectionOpen t : Set W)ᶜ →
          GeometricallyConnected (j ≫ q)

end Langlands.AlgebraicGeometry.Picard
