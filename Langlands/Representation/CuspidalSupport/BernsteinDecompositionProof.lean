import Langlands.Representation.CuspidalSupport.BernsteinDecompositionStatementsFromInputs
import Langlands.Representation.Exponents.LeviSupercuspidalInductionAssociationProof
import Langlands.Representation.Exponents.LeviInductionNoSupercuspidalSubquotientProof
import Langlands.Representation.CuspidalSupport.RationalCuspidalInertiaProductDecompositionProof
import Langlands.Representation.CuspidalSupport.RationalWholeCuspidalDecompositionProof

/-! # The Bernstein decomposition theorem (Renard VI.7.2)

The three statements of Renard VI.7.2 for the actual standard cuspidal data of a standard family
of a connected reductive group over a nonarchimedean local field: the decomposition of the
category of smooth complex representations into the full Bernstein blocks, the splitting of every
subrepresentation of a split representation, and the abelian structure of each block. The proof
applies the published reduction `bernsteinDecompositionStatement_of_inputs` to the published
proofs of Renard VI.5.4, VI.5.2 and of the two decompositions of VI.3.5.
-/

namespace Langlands.CuspidalSupport

universe uF uV

open Langlands.Aubert.General

/-- Renard VI.7.2, Theorem: the full Bernstein blocks, indexed by the inertial classes of the
actual standard cuspidal data of a standard family, decompose the category of smooth complex
representations in the sense of A.IX. The field universe `uF` and the carrier universe `uV` are
arbitrary and independent. -/
theorem bernsteinDecomposition : BernsteinDecompositionStatement.{uF, uV} :=
  bernsteinDecompositionStatement_of_inputs
    RepresentedParabolic.leviSupercuspidalInductionAssociation.{uF, max uF uV}
    RepresentedParabolic.leviInductionNoSupercuspidalSubquotient.{uF, max uF uV}
    rationalCuspidalInertiaProductDecomposition.{uF, max uF uV}
    rationalWholeCuspidalCategoryDecomposition.{uF, uV}
    rationalWholeCuspidalCategoryDecomposition.{uF, max uF uV}

/-- Renard VI.7.2, first Lemma: a subrepresentation of a smooth representation split along the
inertial classes is split along them. -/
theorem bernsteinSplitSubrepresentation : BernsteinSplitSubrepresentationStatement.{uF, uV} :=
  bernsteinSplitSubrepresentation_of_decomposition bernsteinDecomposition

/-- Renard VI.7.2: the decomposition theorem, the splitting of subrepresentations of split
representations, and the abelian structure of every full Bernstein block, with the preadditive
structure inherited from the category of smooth representations. -/
theorem bernsteinDecompositionStatements : BernsteinDecompositionStatements.{uF, uV} :=
  ⟨bernsteinDecomposition, bernsteinSplitSubrepresentation, bernsteinBlockAbelian⟩

end Langlands.CuspidalSupport
