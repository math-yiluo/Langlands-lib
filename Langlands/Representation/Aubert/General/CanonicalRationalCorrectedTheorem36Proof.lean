import Langlands.Representation.Aubert.General.CanonicalRationalCorrectedTheorem36ReductionProof
import Langlands.Representation.CuspidalSupport.RationalWholeCuspidalDecompositionProof
import Langlands.Representation.Aubert.General.RationalCorrectedGradedVanishingProof

/-!
# Corrected Theorem 3.6 for the canonical actual complex

Aubert (1995), Théorème 3.6, in the corrected form of the 1996 erratum
(Théorème, display (∗), printed p. 4687), on the canonical actual rational-point
families: for every connected reductive group over a nonarchimedean local field,
every linear order on the simple relative roots, every standard `I` and every
smooth `E` in the actual support category `Alg({I})`, the actual normalized
complex of `E` is exact strictly before its retained terminal term.

The proof applies the reduction `canonicalRationalCorrectedTheorem36Reduction`
to Renard VI.3.5, `CuspidalSupport.rationalWholeCuspidalCategoryDecomposition`,
taken at carrier universe `max (u + 1) v`, and to the corrected graded vanishing
theorem `rationalCorrectedGradedVanishing`.
-/

universe u v

namespace Langlands.Aubert.General.RationalPointFamily

/-- **Corrected Theorem 3.6 for the canonical actual complex** (Aubert 1995,
Théorème 3.6, corrected by the 1996 erratum, Théorème, display (∗), p. 4687).
For every nonarchimedean local field, every connected reductive group with its
maximal split torus, generic cocharacter, canonical point topology and canonical
standard parabolic, Levi and unipotent families, every linear order on the simple
relative roots, every standard `I` and every smooth `E` in the actual support
category `Alg({I})`, the actual normalized complex of `E` is exact strictly before
its retained terminal term. There is no hypothesis. -/
theorem canonicalRationalCorrectedTheorem36 :
    CanonicalRationalCorrectedTheorem36Statement.{u, v} :=
  canonicalRationalCorrectedTheorem36Reduction.{u, v}
    CuspidalSupport.rationalWholeCuspidalCategoryDecomposition.{u, max (u + 1) v}
    rationalCorrectedGradedVanishing.{u, v}

end Langlands.Aubert.General.RationalPointFamily
