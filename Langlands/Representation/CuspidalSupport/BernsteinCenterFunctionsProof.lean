import Langlands.Representation.CuspidalSupport.BernsteinBlockCenterFunctionsReduction
import Langlands.Representation.CuspidalSupport.BernsteinCenterFunctionsReduction
import Langlands.Representation.CuspidalSupport.BernsteinBlockHomEquivalenceProof
import Langlands.Representation.CuspidalSupport.InducedProgeneratorCenterInclusionProof
import Langlands.Representation.CuspidalSupport.BernsteinBlockCenterFunctionsInvariantCenterProof
import Langlands.Representation.CuspidalSupport.BernsteinSupportInvarianceReduction
import Langlands.Representation.CuspidalSupport.BernsteinDecompositionProof
import Langlands.Representation.Exponents.LeviSupercuspidalInductionAssociationProof

/-! # The Bernstein centre as functions on `Ω(G)` (Renard VI.10.4, Theorem, second sentence): proof

The centre `ℨ(G)` of the category of smooth representations is the algebra of functions on
`Ω(G)` that are polynomial on every component, an element `z` corresponding to the scalars by
which it acts on the representations `i_{P_a}^G(ρ_a ⊗ ω)`. The proof applies the published
reduction `bernsteinCenterFunctions_reduction` to the first sentence of the Theorem, obtained by
the published reduction `bernsteinBlockCenterFunctions_reduction`, and to unconditional theorems
of the Library.
-/

namespace Langlands.CuspidalSupport

universe uF uV

/-- Renard VI.10.4, Theorem, second sentence, with Remark 1: every element of the centre of the
category of smooth representations acts on every `i_{P_a}^G(ρ_a ⊗ ω)` by a scalar, these
scalars form a function on `Ω(G)` polynomial on every component, the element is determined by
them, and every such function arises. -/
theorem bernsteinCenterFunctions : BernsteinCenterFunctionsStatement.{uF, uV} :=
  bernsteinCenterFunctions_reduction.{uF, uV}
    (bernsteinBlockCenterFunctions_reduction.{uF, uV}
      bernsteinBlockHomEquivalence.{uF, uV}
      Langlands.Aubert.General.RepresentedParabolic.inducedProgeneratorCenterInclusion.{uF,
        max uF uV}
      (bernsteinAssociatedSupportInvariance_reduction.{uF, uV}
        Langlands.Aubert.General.RepresentedParabolic.leviSupercuspidalInductionAssociation.{uF,
          max uF uV})
      bernsteinInvariantCenterInclusion.{uF, uV})
    bernsteinDecomposition.{uF, max uF uV}
    (bernsteinAssociatedSupportInvariance_reduction.{uF, uV}
      Langlands.Aubert.General.RepresentedParabolic.leviSupercuspidalInductionAssociation.{uF,
        max uF uV})

end Langlands.CuspidalSupport
