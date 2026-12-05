import Langlands.Automorphic.DivisionOutsideComponentsZetaComparisonReduction
import Langlands.Automorphic.DivisionZetaSemilocalAssembly
import Langlands.Automorphic.DivisionGlobalZetaFunctionalEquationProof
import Langlands.Automorphic.DivisionMemberSphericalZetaQuotientProof
import Langlands.Automorphic.DivisionMemberZetaCharacterChangeProof
import Langlands.Representation.GodementJacquet.SimpleAlgebra.NonsplitAbsolutelyCuspidalZetaDataProof
import Langlands.Representation.GodementJacquet.SimpleAlgebra.IdempotentInductionZetaDataProof

/-! # Comparison of the products of local zeta quotients on the exceptional places

For two irreducible summands of `L²([G'])` of a division unit group with the same
components outside a finite set `Ω` of places, the products over `Ω` of their local
zeta quotients agree up to a nonzero constant.

The semilocal comparison over a finite block `S ⊇ Ω` follows from the global zeta
functional equation `DivisionZeta.divisionGlobalZetaFunctionalEquation` and the local
zeta data at the nonsplit places. The reduction
`divisionOutsideComponentsZetaComparisonReduction` cancels the spherical quotients
on `S \ Ω` and transports the remaining pairs to the prescribed additive
characters and Haar measures.
-/

namespace Langlands.Automorphic.DivisionHeckeClass

/-- The products over `Ω` of the local zeta quotients of two summands of `L²([G'])`
with the same components outside `Ω` (`IsOutsideComponentsMember`) agree up to a nonzero
constant. -/
theorem divisionOutsideComponentsZetaComparison :
    DivisionOutsideComponentsZetaComparisonStatement :=
  divisionOutsideComponentsZetaComparisonReduction
    (divisionOutsideComponentsSemilocalZetaComparison_of
      DivisionZeta.divisionGlobalZetaFunctionalEquation
      Langlands.GodementJacquet.SimpleAlgebra.nonsplitAbsolutelyCuspidalZetaData
      Langlands.GodementJacquet.SimpleAlgebra.idempotentInductionZetaData)
    divisionMemberSphericalZetaQuotient divisionMemberZetaCharacterChange

end Langlands.Automorphic.DivisionHeckeClass
