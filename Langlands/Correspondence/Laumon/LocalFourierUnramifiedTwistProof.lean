import Langlands.Correspondence.Laumon.LocalFourierUnramifiedTwistReductionProof
import Langlands.Correspondence.Laumon.LocalFourierBaseLineTensorProof

/-!
# The local Fourier transforms commute with unramified twists

Proof of `LocalFourierUnramifiedTwistStatement` (derived formulation of Henniart (1988), §4.3):
the implication `localFourierUnramifiedTwistReduction` of
`Langlands.Correspondence.Laumon.LocalFourierUnramifiedTwistReductionProof`, which derives the
statement from `LocalFourierBaseLineTensorStatement`, applied to `localFourierBaseLineTensor` of
`Langlands.Correspondence.Laumon.LocalFourierBaseLineTensorProof`, which proves that premise.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- **The local Fourier transforms commute with unramified twists** (derived formulation of
Henniart §4.3): for every additive character `ψ`, phase `φ`, compatible system `S`, unramified
`ℓ`-adic character `χ` with unramified line `L` and lisse sheaf `V` at the origin, there is an
isomorphism from the degree-one local Fourier stalk of `V ⊗ L` to that of `V` carrying the action
of each `σ'` to `χ(σ')` times the action on the second stalk
(`LocalFourierUnramifiedTwistStatement`); from `localFourierUnramifiedTwistReduction` and
`localFourierBaseLineTensor`. -/
theorem localFourierUnramifiedTwist : LocalFourierUnramifiedTwistStatement.{u} :=
  localFourierUnramifiedTwistReduction localFourierBaseLineTensor

end Langlands.Henniart.Laumon
