import Langlands.Representation.Aubert.General.CanonicalRationalSharpClassFormulaReductionProof
import Langlands.Representation.CuspidalSupport.RationalWholeCuspidalDecompositionProof
import Langlands.Representation.Aubert.General.RationalCorrectedGradedVanishingProof

/-!
# The signed class formula for the canonical actual terminal cokernel

Aubert (1995), Corollaire 3.9 (a), on the full support category, for the
canonical actual rational-point families: for every connected reductive group
over a nonarchimedean local field, every standard `I` and every finite-length
smooth `E` in `Alg({I})` whose terminal cokernel `E#` has finite length,
`D_G([E]) = (-1)^{|I|} [E#]` in the finite-length Grothendieck group.

The proof applies the reduction `canonicalRationalSharpClassFormulaReduction` to
the whole-category cuspidal decomposition `rationalWholeCuspidalCategoryDecomposition`
(Renard VI.3.5), taken at carrier universe `max (u + 1) v`, and to the corrected
graded vanishing `rationalCorrectedGradedVanishing` (Aubert's erratum,
pp. 4688–4689, with the Ban–Jantzen correction).
-/

universe u v

namespace Langlands.Aubert.General.RationalPointFamily

/-- **The signed class formula for the canonical terminal cokernel** (Aubert
1995, Corollaire 3.9 (a), extended to `Alg({I})` by the 1996 erratum). For every
nonarchimedean local field, every connected reductive group with its maximal
split torus, generic cocharacter, canonical point topology and canonical
standard parabolic, Levi and unipotent families, the canonical root association
and every linear order on the simple roots, every proof of finite-length
preservation used to build `D_G`, every standard `I` and every finite-length
smooth `E` in the support category of `L_I` whose terminal cokernel `E#` has
finite length, `D_G([E]) = (-1)^{|I|} [E#]`. There is no hypothesis. -/
theorem canonicalRationalSharpClassFormula :
    CanonicalRationalSharpClassFormulaStatement.{u, v} :=
  canonicalRationalSharpClassFormulaReduction.{u, v}
    CuspidalSupport.rationalWholeCuspidalCategoryDecomposition.{u, max (u + 1) v}
    rationalCorrectedGradedVanishing.{u, v}

end Langlands.Aubert.General.RationalPointFamily
