import Langlands.Correspondence.Laumon.LocalFourierUnramifiedTwist

/-!
# Reduction of the unramified-twist compatibility to the base-line tensor comparison

Henniart 1988, §4.3, p. 510, derives the compatibility of the local Fourier transforms with
unramified twists from the geometric origin of the transforms. In the Library's model the
geometric input is `LocalFourierBaseLineTensorStatement`: for one compatible system, the local
Fourier stalk of the derived tensor product of an input with the pulled-back unramified line is
identified with that of the input, with the arithmetic actions twisted by the character. This
file states that this comparison implies `LocalFourierUnramifiedTwistStatement`.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- **Reduction of the unramified-twist compatibility.** In every universe `u`,
`LocalFourierBaseLineTensorStatement` implies `LocalFourierUnramifiedTwistStatement`: the base-line
tensor comparison of the local kernels, for some compatible system, gives for every additive
character, phase and compatible system the isomorphism of local Fourier stalks of `V ⊗ L` and `V`
that twists the arithmetic actions by the unramified character. -/
def LocalFourierUnramifiedTwistReductionStatement : Prop :=
  LocalFourierBaseLineTensorStatement.{u} → LocalFourierUnramifiedTwistStatement.{u}

end Langlands.Henniart.Laumon
