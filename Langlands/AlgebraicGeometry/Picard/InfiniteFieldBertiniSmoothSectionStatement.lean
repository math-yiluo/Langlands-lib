import Langlands.AlgebraicGeometry.Picard.Ample
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Bertini's theorem over an infinite field: a smooth divisor of an ample power -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.AlgebraicGeometry.Picard

/-- Bertini's theorem over an infinite field, for an ample line bundle. Let `k` be an infinite
field, `p : X ⟶ Spec k` smooth of relative dimension `d + 1` and proper, and `L` an ample line
bundle on `X`. Then there are a positive integer `n`, a global section `s` of `L ^ n` and a
closed immersion `j : Y ⟶ X` whose image is the vanishing locus of `s` (the complement of the
generation locus `X_s`) such that `Y` is smooth of relative dimension `d` over `k`. -/
def InfiniteFieldBertiniSmoothSectionStatement : Prop :=
  ∀ (k : Type u) [Field k] [Infinite k] (X : Scheme.{u}) (p : X ⟶ Spec (.of k)) (d : ℕ),
    SmoothOfRelativeDimension (d + 1) p → IsProper p →
      ∀ L : LineBundle X, L.IsAmple →
        ∃ (n : ℕ) (_ : 1 ≤ n) (s : L.powSections n) (Y : Scheme.{u}) (j : Y ⟶ X),
          IsClosedImmersion j ∧ Set.range j = (L.sectionOpen s : Set X)ᶜ ∧
            SmoothOfRelativeDimension d (j ≫ p)

end Langlands.AlgebraicGeometry.Picard
