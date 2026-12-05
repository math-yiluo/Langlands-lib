# Identifying the scheme and block intertwining operators

The Tits representative of a block permutation is a permutation matrix
times a diagonal sign matrix. Its signs are constant within each block,
as each coordinate there has the same number of inversions up to the
fixed block multiplicities. Thus the sign matrix commutes with the Levi
action on the source blocks. Conjugation of the Levi corresponds to
block permutation, so `weylConjEmbeddedEquiv` acts by tensor reindexing.

`schemeBlockDeterminants` and `schemeParameterMap` pull block parameters
back to the scheme Levi. The transported character is the character of
the twist \(s\) on the embedded Levi. At this parameter `schemeSourceBridge`
acts as the identity on sections. The target map `schemeTargetBridge` sends
the value at \(w_\sigma^{-1}g\) through the tensor reindexing.

`alignSchemeIntertwiner` composes with these maps on the source and target.
`isIntertwiningIntegral_alignSchemeIntertwiner` transports the weak integral
by the inducing equivalence and evaluates the target at \(w_\sigma g\).
The Weyl translations cancel, and inverse reindexing recovers the value in
the definition of `IsIntertwiningIntegral`. This matches the operator
in Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §I.1, p. 607,
under the conventions of [the statement](UnnormalizedExistence.md).
