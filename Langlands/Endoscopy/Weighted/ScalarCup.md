# Restriction of the finite evaluation cup in a tower of local fields

For a tower $F\subset E\subset P$, `ScalarCup D D'` identifies two
representations over the integers, with the lower Galois action restricted
along $\operatorname{Gal}(P/E)\to\operatorname{Gal}(P/F)$. The construction
is designed for the cocharacter lattices of tori split over a common field.

`tensor` tensors the given lattice isomorphism with the identity on the
units of $P$. Equivariance on simple tensors gives equivariance on the
whole tensor product. Thus `cocycle` restricts a tensor cocycle. In the
dual direction `character` and `boundary` use the inverse lattice map.
`exponential` proves compatibility with the exponential boundary by
pulling back the additive logarithm along the same inverse. Contraction
of the restricted boundary with a transported tensor agrees with the
original contraction, as one sees on simple tensors. Hence `cup` identifies
the upper evaluation cup with restriction of the lower cup as cochains.

Assume now that $F$ and $E$ are nonarchimedean local fields with finite
extension of valued fields and continuous inclusion, and $P$ is finite
Galois over both. The lower invariant may use a separable closure $K$ of
$F$ containing $P$, while the upper one uses a field $L$ containing $P$
that is a separable closure of both bases, with compatible towers.
`invariant_restrict` gives multiplication by $[E:F]$ on the invariant.
First apply `finiteInvariant_relativeRestriction` with the common closure
$L$. To compare the two closures for the lower invariant, realize the
relative class by a matrix splitting of a central simple algebra. Both
invariants compute the same local Brauer invariant by
`finiteInvariant_relativeClass`.

`ScalarCup.value` consequently sends a finite cup value $v$ to $v^{[E:F]}$.
The restricted two-cocycle represents the restriction of the cohomology
class by functoriality. For the exponential phase, an arbitrary rational
representative of the new invariant differs from the degree times a
representative of the old one by an integer, which leaves the exponential
unchanged.
