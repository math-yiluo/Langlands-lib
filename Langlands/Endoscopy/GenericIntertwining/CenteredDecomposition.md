# Reflected factors for finite sums of centered blocks

For a common-closure Weil–Deligne pair $A$, `CenteredDecomposition A`
specifies an isomorphism to a finite direct sum of the blocks in
`CenteredBlock`, with a length and a unitarizable Weil representation
for each summand. This is a sufficient condition on the pairs entering
the normalizing factors of AGIKMS v3, §1.7 and Theorem 1.8.1. Its use
requires an actual decomposition.

`ConjugatePairEquiv.sum` assembles conjugate-linear isomorphisms from
each summand to its own dual. Finiteness identifies the direct sum with
the product of the underlying spaces. The resulting tuple of linear
functionals gives one functional on the direct sum by the universal
property. Testing it on the canonical inclusions proves compatibility
with the inverse-element dual action and with negative-transpose
monodromy. This also works for an empty sum.

`CenteredDecomposition.conjugateDual` pulls this map back along the
specified isomorphism using its dual on the target. At the base field,
`ReflectedPair.of_centered` takes continuous underlying Weil actions on
$A$ and $B$, a linear isomorphism $A^\vee\simeq B$ of pairs and a
centered decomposition of $A$. It concludes the reflected Euler and
epsilon tests by `ReflectedPair.of_conjugateDual`. No decomposition of
$B$ or additional matrix or conductor comparison is required.
