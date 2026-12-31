# Spectral translation of centered complex adjoint factors

The definition `WallBlock.Translates b b₀ s` expresses two identities
for the inverse Arthur multipliers. At a variable $z$, the multiplier of
`b` equals that of `b₀` at $z+s$. For their duals the argument on the
right is $z-s$. These equations use the values of the quotients as
defined in `GradedFactor.inverseArthur`, with Lean's division convention
at zeros. They do not assert regularity there.

## Translation of individual factors

The identities follow for complex Weil blocks when the character list of
`b` is a permutation of the list of `b₀` shifted by `Langlands.Archimedean.ComplexBlock.twist s` and the
same additive character and positive measure scale are used. The proof
uses the explicit local factors from `ArchimedeanAttachment` and
`ArchimedeanScaling`.

For weight $k$ and exponent $t$ the shifted Gamma argument is
$z+(t+s+|k|/2)=(z+s)+(t+|k|/2)$. For epsilon the sum of exponents on the
positive scale $|a|$ is $2(t+s)+2(z-1)=2t+2(z+s-1)$. The angular
character and phase are unchanged. The proofs `normShift_denominator`
and `normShift_epsilon` give the resulting identities. Permutation
invariance and the finite product formulas give
`ComplexBlocks.inverseArthur_shift`, including the numerator evaluated
at $1+z$. Inversion negates both character parameters, so
`normShift_inverse` gives the opposite shift on dual lists.

## Signed products

`signedPinned_translate` extends translation on the first positive set
of a weight path to its signed support. For a negative weight $β$ the
dual contributes $-s_0(-β)=s_0(β)$. Multiplying gives
`spectralProduct_translate` for any subset of the support, with the
same factor from the absolute lattice on both sides.

For a complex pinned path `Z`, compatible split twist and unitary original
and centered character data, `centered_translate` applies this calculation
using the character permutation from `centered_blocks`. Linearity of
`SplitMatrices.Spans.shiftMap` gives `PinnedPath.shift_add`.
Consequently `centered_spectralProduct` identifies the product for the
original data at $ν$ with the centered product at
$ν+\mathrm{torusExponent}(P,d)$, using the complex field degree and the
constant absolute factor one. This is an identity of scalar functions.
