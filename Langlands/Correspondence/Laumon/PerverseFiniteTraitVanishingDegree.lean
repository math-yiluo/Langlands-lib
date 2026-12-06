import Langlands.Correspondence.Laumon.PerverseStrictTraitSectionsReduction
import Langlands.Correspondence.Laumon.PerverseStrictTraitSectionsProof

/-!
# Concentration of the finite-trait vanishing cycles in degree `-1`

For a complex on the affine line with perverse Weil realization, the vanishing cycles of its
pullback to the trait at a finite point are concentrated in degree `-1` at the geometric special
point (Laumon 1987, (2.3.2)).
-/

universe u

namespace Langlands.Henniart.Laumon

/-- **Concentration of the finite-trait vanishing cycles in degree `-1`** (Laumon 1987, (2.3.2)). -/
theorem perverseFiniteTraitVanishingDegree : PerverseFiniteTraitVanishingDegreeStatement.{u} :=
  perverseFiniteTraitVanishingDegreeSectionsReduction perverseStrictTraitSectionsInjective

end Langlands.Henniart.Laumon
