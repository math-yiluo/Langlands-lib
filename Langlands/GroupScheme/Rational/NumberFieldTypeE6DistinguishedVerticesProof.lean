import Langlands.GroupScheme.Rational.NumberFieldTotallyComplexOuterTypeAMiddleObstructionProof
import Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeE6IsotropyProof
import Langlands.GroupScheme.Rational.NumberFieldTypeE6BranchOfIsotropy
import Langlands.GroupScheme.Rational.NumberFieldTypeE6NodeReduction

/-! # The distinguished vertices α₂ and α₄ of E₆ over totally complex number fields -/

universe u

namespace Langlands.GroupScheme

/-- Over a totally complex number field, the vertices numbered `1` and `3` by
`CartanMatrix.E 6` (Bourbaki's `α₂` and `α₄`) of every actual Tits index of a simply connected
absolutely almost-simple group of type `E₆` are distinguished. Isotropy gives the short-arm
vertex `α₂`, and the nonvanishing middle Tits obstruction of anisotropic outer forms of type
`A_{2m+1}` excludes the indices in which `α₄` is not distinguished. -/
theorem numberFieldTotallyComplexTypeE6DistinguishedVertices :
    NumberFieldTotallyComplexTypeE6DistinguishedVerticesStatement.{u} :=
  numberFieldTypeE6DistinguishedVerticesReduction
    (numberFieldTotallyComplexTypeE6BranchDistinguished_of_isotropy
      numberFieldTotallyComplexTypeE6Isotropy)
    numberFieldTotallyComplexOuterTypeAMiddleObstruction

end Langlands.GroupScheme
