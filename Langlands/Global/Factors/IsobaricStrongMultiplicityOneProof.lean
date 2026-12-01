import Langlands.Global.Factors.CuspidalInducingDataRigidityProof
import Langlands.Global.Factors.IsobaricStrongMultiplicityOneReduction
import Langlands.Representation.Archimedean.RealStandardIsotypicParameterUniquenessProof

/-!
# Strong multiplicity one for isobaric automorphic representations of `GL_(r+1)`

Getz–Hahn (2024), Corollary 11.7.3: two isobaric irreducible automorphic operator
subquotients of `GL_(r+1)` over a number field whose restrictions to `GL_(r+1)(F_v)`
share an irreducible admissible subrepresentation at every finite place `v` outside a
finite set are equivalent as full operator representations.

The proof applies the reduction
`isobaricStrongMultiplicityOne_of_rigidity_and_real_parameters` to its two premises:
the rigidity of cuspidal inducing data `cuspidalInducingDataRigidity` (Getz–Hahn,
Theorem 10.7.2) and the real standard-module parameter uniqueness
`Langlands.Archimedean.realStandardIsotypicParameterUniqueness`.
-/

set_option autoImplicit false

universe u uQ

namespace Langlands.Global

/-- **Strong multiplicity one for isobaric representations** (Getz–Hahn 2024,
Corollary 11.7.3). The reduction
`isobaricStrongMultiplicityOne_of_rigidity_and_real_parameters` applied to
`cuspidalInducingDataRigidity` at the universes `u` and `uQ` and to
`Langlands.Archimedean.realStandardIsotypicParameterUniqueness` at the universes
`u` and `u`. -/
theorem isobaricStrongMultiplicityOne : IsobaricStrongMultiplicityOneStatement.{u, uQ} :=
  isobaricStrongMultiplicityOne_of_rigidity_and_real_parameters.{u, uQ}
    cuspidalInducingDataRigidity.{u, uQ}
    Langlands.Archimedean.realStandardIsotypicParameterUniqueness.{u, u}

end Langlands.Global
