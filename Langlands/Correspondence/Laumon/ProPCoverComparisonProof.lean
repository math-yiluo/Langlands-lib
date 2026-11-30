import Langlands.Correspondence.Laumon.ProPCoverComparisonReduction
import Langlands.Correspondence.Laumon.AffineEtaleFundamentalGroupCohomologyProof
import Langlands.Correspondence.Laumon.FreeProPComparisonProof
import Langlands.Correspondence.Laumon.ArtinSchreierComparisonProof
import Langlands.Correspondence.Laumon.ArtinSchreierLaurentPolynomialProof

/-!
# The Artin–Schreier comparison of covers with `p`-group monodromy

Katz (1986), Proposition (1.4.2), p. 79: for a ring `R` of characteristic `p` with connected
spectrum, `Spec R[T]` and `Spec R((T⁻¹))` are connected, the map of their maximal pro-`p`
fundamental group quotients is bijective, and pullback is an equivalence on finite étale covers
with `p`-group monodromy.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- The Artin–Schreier comparison of covers with `p`-group monodromy of `Spec R[T]` and
`Spec R((T⁻¹))`: the reduction `artinSchreierCoverComparison_of_comparisons` applied to the
`𝔽_p`-cohomology of connected affine schemes, the comparison of free pro-`p` groups, the
Artin–Schreier cohomology of affine schemes and the Artin–Schreier comparison of `R[T]` and
`R((T⁻¹))`. -/
theorem artinSchreierCoverComparison : ArtinSchreierCoverComparisonStatement.{u} :=
  artinSchreierCoverComparison_of_comparisons.{u}
    affineEtaleFundamentalGroupCohomology.{u} freeProPComparison.{u + 1}
    affineArtinSchreierCohomology.{u} artinSchreierLaurentPolynomial.{u}

end Langlands.Henniart.Laumon
