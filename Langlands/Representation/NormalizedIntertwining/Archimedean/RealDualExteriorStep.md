# Translating a singleton down by one weight

Let $d$ have exponent $s$ and weight $w$, with unitary discrete induced
parameter over the reals. Thus $w>0$. The character data `nextData d`
have exponent $s$ and weight $w+1$. Let $J$ and $X$ be centered length-one
segment quotients of irreducible admissible real rank-two blocks with the
respective induced parameters.

`RealDualExteriorStep` identifies the generalized central character space of
$X$ tensored with the dual defining module twisted by half the trace, for the
character with parameter $(s+w/2,s-w/2)$. It is a copy of $J$, with a pair
intertwining inclusion and retraction whose composite on the tensor product
is the action of a central element. This is `RealSegmentCentralProjection`.

The proof `realDualExteriorStep` uses `positiveFlag` and `singletonInduction`
to realize $X$ by cohomological induction from a line. Apply
`thetaParabolicTensor` to bring the shifted dual to its coefficient. By
`realDualExteriorLine` the resulting coefficient has a quotient line with
the positive flag action of weight $w$. Its kernel has the flag action of
weight $w+2$. The two trace calculations follow by adding the respective
signed half differences of diagonal entries. The kernel calculation uses
the fact that every tensor with a one-dimensional first factor can be
written with the same first vector.

The normalized pairs for $w$ and $w+2$ have different largest real parts.
By `realPairedNormalizedCharacter_eq_iff` and
`exists_normalizedCentralDifference`, a central element takes the values one
and zero at the two characters. `paired_covariant` shows that this element
kills evaluation of every covariant taking values in the kernel. The
quotient has the required coinduction character by
`realDualExteriorCovariant` and gives $J$ by `singletonInduction`.
The splitting argument `centralProjectionOfQuotient` from
`RealSegmentQuotientProjection` now gives the asserted projection.
