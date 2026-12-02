import Langlands.Representation.CuspidalSupport.BernsteinBlockCenterFunctionsReduction
import Langlands.Representation.CuspidalSupport.BernsteinBlockHomEquivalenceProof
import Langlands.Representation.CuspidalSupport.InducedProgeneratorCenterInclusionProof
import Langlands.Representation.CuspidalSupport.BernsteinBlockCenterFunctionsInvariantCenterProof
import Langlands.Representation.CuspidalSupport.BernsteinSupportInvarianceReduction
import Langlands.Representation.Exponents.LeviSupercuspidalInductionAssociationProof

/-! # The centre of a Bernstein block (Renard VI.10.4, Theorem, first sentence): proof

The centre of the Bernstein block `M(G)_Ω` of a cuspidal datum `a = (M, ρ)` is isomorphic to
the algebra of polynomial functions on `Ω`, the value of `z` at `(M, ρ ⊗ ω)_G` being the scalar
by which `z` acts on `i_P^G(ρ ⊗ ω)`. The proof applies the published reduction
`bernsteinBlockCenterFunctions_reduction` to unconditional theorems of the Library.
-/

namespace Langlands.CuspidalSupport

universe uF uV

/-- Renard VI.10.4, Theorem, first sentence, with Remark 1: every `i_P^G(ρ ⊗ ω)` lies in the
Bernstein block of `a = (M, ρ)`, and the centre of that block is isomorphic, as a ring, to the
algebra of the elements of `ℂ[X(M)]` constant on the association classes of the twists
`(M, ρ ⊗ ω)`, each central `z` acting on `i_P^G(ρ ⊗ ω)` by its value at `ω`. -/
theorem bernsteinBlockCenterFunctions : BernsteinBlockCenterFunctionsStatement.{uF, uV} :=
  bernsteinBlockCenterFunctions_reduction.{uF, uV}
    bernsteinBlockHomEquivalence.{uF, uV}
    Langlands.Aubert.General.RepresentedParabolic.inducedProgeneratorCenterInclusion.{uF,
      max uF uV}
    (bernsteinAssociatedSupportInvariance_reduction.{uF, uV}
      Langlands.Aubert.General.RepresentedParabolic.leviSupercuspidalInductionAssociation.{uF,
        max uF uV})
    bernsteinInvariantCenterInclusion.{uF, uV}

end Langlands.CuspidalSupport
