# The real scalar and unitary actions of the multiplier twist

The positive split scalar `a` has real multiplier `a²`. The
compact twist at this scalar is therefore `a^e`, and its
Lie differential takes the positive scalar generator to `e`.

The unitary compact has multiplier one and the unitary Lie
algebra has zero multiplier coordinate. Thus the identity
gives `clozelMultiplierTwistUnitaryEquiv` on the unitary compact
and intertwines the restricted Lie actions by
`clozelMultiplierLieTwist_unitary`.

`isHarrisEssentiallyUnitarizable_clozelMultiplierTwist` uses an
invariant positive form of the untwisted actual pair. On the
matrix pair, scaling both arguments by the compact character
multiplies the form by `|ν|^e`. On the real Lie form the
multiplier coordinate is real, so the two scalar terms in the
infinitesimal identity sum to `e` times that coordinate. The
original Lie terms sum to zero. This gives essential
unitarizability with real parameter `e`.
