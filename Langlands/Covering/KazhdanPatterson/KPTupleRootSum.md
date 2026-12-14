# The weighted character identity for tuple sums

`kpTupleNumerator` sums the products of the tuple characters over an indexed
family of diagonals. When their $m$-th powers represent conjugates of a
regular semisimple element, `kpTupleLeviSum_weight` shows that multiplying
`kpTupleLeviSum` by the ambient Weyl factor gives this numerator. On each
diagonal the relative discriminant equals the full discriminant, and the
Weyl factor is positive and conjugacy invariant.

For a regular semisimple $a$, fix a simultaneous singleton class system and
a root $s^n=a$. Under the Hilbert pairing and diagonal cocycle hypotheses,
`KPTupleRootClasses.star_eq` shows that a class index suffices to identify
all twisted star images in the fibre. Indeed, after a common conjugation
the diagonal star formula reduces each image to the section at the same
coordinatewise power.

`KPTupleRootClasses.lift_sum` compares the proposed character values in the
normalization of `IsKPCharacterLift`. Assume $|n|_F=1$ and the center degree
is one. Take characters constant on scalar power fibres and let the ordinary
values on the matrix fibre be the relative discriminant sums at $m=1$. Then
the weighted sum with star ratios equals the Weyl factor at $a$ times $n^r$
times the relative discriminant sum for $s$ at $m=n$. Indeed the normalizing
constant is one, and every root gives the same numerator. With no class
indices the numerator vanishes. Otherwise the ratios are one and the fibre
cardinality is exactly $n^r$. This comparison of sums leaves the character
interpretations of their terms to the induced character formulas.
