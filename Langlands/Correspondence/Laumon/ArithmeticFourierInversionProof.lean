import Langlands.Correspondence.Laumon.FourierInversionReduction
import Langlands.Correspondence.Laumon.FourierWeilComparisonProof
import Langlands.Correspondence.Laumon.WeilRealizationFullyFaithfulProof
import Langlands.Correspondence.Laumon.WeilRealizationTateTwistProof

/-! # Inversion of the arithmetic Fourier transform -/

universe u

-- Use the instances with which the arithmetic Fourier transform was defined.
attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

/-- **Inversion of the arithmetic Fourier transform** (Laumon (1.2.2.1) and Corollaire (1.2.2.3),
pp. 141–143). For a finite field `k`, a prime `ℓ ≠ char k` and a nontrivial additive character
`ψ`, applying the arithmetic transform twice is naturally isomorphic to pullback along `x ↦ -x`
followed by the Tate twist `(-1)`. One comparison `ρ` of this functor under Weil realization with
`weilInversionTarget k ℓ` serves for all comparisons `e` of the transforms and all Weil inversions
`β`: some arithmetic inversion realizes to `e` applied twice, then `β`, then `ρ⁻¹`. The proof
applies `arithmeticFourierInversionReduction` to the comparison of the arithmetic and Weil
transforms, full faithfulness of Weil realization and its compatibility with Tate twists. -/
theorem arithmeticFourierInversion : ArithmeticFourierInversionStatement.{u} :=
  arithmeticFourierInversionReduction arithmeticFourierWeilComparison
    weilRealizationFullyFaithful weilRealizationTateTwist

end Langlands.Henniart.Laumon
