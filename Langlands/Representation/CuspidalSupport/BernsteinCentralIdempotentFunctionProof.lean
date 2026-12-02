import Langlands.Representation.CuspidalSupport.BernsteinBlockCenterFunctionsReduction
import Langlands.Representation.CuspidalSupport.BernsteinCenterFunctionsReduction
import Langlands.Representation.CuspidalSupport.BernsteinCentralIdempotentFunctionReduction
import Langlands.Representation.CuspidalSupport.BernsteinCentralProjectorReduction
import Langlands.Representation.CuspidalSupport.BernsteinBlockHomEquivalenceProof
import Langlands.Representation.CuspidalSupport.InducedProgeneratorCenterInclusionProof
import Langlands.Representation.CuspidalSupport.BernsteinBlockCenterFunctionsInvariantCenterProof
import Langlands.Representation.CuspidalSupport.BernsteinSupportInvarianceReduction
import Langlands.Representation.CuspidalSupport.BernsteinDecompositionProof
import Langlands.Representation.Exponents.LeviSupercuspidalInductionAssociationProof

/-! # The central idempotent of a block as a characteristic function (Renard VI.10.4, Remark 2):
proof

An element of the centre of the category of smooth representations is the central idempotent
`e_Ω` of the block of an inertial class `s` exactly when it acts on `i_{P_a}^G(ρ_a ⊗ ω)` by `1`
for the data `a` of `s` and by `0` for the other data. The proof applies the published
reduction `bernsteinCentralIdempotentFunction_reduction` to the second sentence of the VI.10.4
Theorem, obtained by the published reductions `bernsteinCenterFunctions_reduction` and
`bernsteinBlockCenterFunctions_reduction`, and to the VI.7.4 idempotents given by
`bernsteinCentralIdempotent_of_decomposition`.
-/

namespace Langlands.CuspidalSupport

universe uF uV

/-- Renard VI.10.4, Remark 2: `z` is the identity on the block of `s` and zero on every other
block exactly when it acts on every `i_{P_a}^G(ρ_a ⊗ ω)` by `1` if `a` lies in `s` and by `0`
otherwise. -/
theorem bernsteinCentralIdempotentFunction :
    BernsteinCentralIdempotentFunctionStatement.{uF, uV} :=
  bernsteinCentralIdempotentFunction_reduction.{uF, uV}
    (bernsteinCenterFunctions_reduction.{uF, uV}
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
          max uF uV}))
    (bernsteinCentralIdempotent_of_decomposition.{uF, max uF uV}
      bernsteinDecomposition.{uF, max uF uV})

end Langlands.CuspidalSupport
