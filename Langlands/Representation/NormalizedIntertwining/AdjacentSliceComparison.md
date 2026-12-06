# Restriction to the active parameter of an adjacent intertwiner

For an adjacent transposition of \(i,j\), the slice parameter \(z\) sets
the parameter of block \(i\) to \(z\) and all others to zero.
`RationalFamily.adjacentSliceRestriction` restricts a rational presentation
to this slice when the original denominator is nonzero at some point of the
slice. It pulls back the scalar denominator and polynomial compact numerator
along the inclusion of character parameters. The actual intertwining maps
are the original numerators evaluated on the slice.

An unnormalized presentation for the adjacent transposition satisfies this
nonvanishing condition. The transposition has the unique inversion \((i,j)\),
so its convergence hypothesis is a single inequality on
\(\operatorname{Re}(s_i-s_j)\). The slice takes every value of \(s_i-s_j\),
including real values above the convergence threshold.

`RationalFamily.adjacentSlice_cleared` assumes a common measure on the Borel
sets of the field and an unnormalized presentation for that measure. Set
\(t\) to the slice point with \(t_i=s_i-s_j\). For any compact restriction
of an induced section, the theorem equates the compact numerator at \(s\)
multiplied by the denominator at \(t\) with the compact numerator at \(t\)
multiplied by the denominator at \(s\). The section can start at any
parameter because transport preserves its restriction to the maximal
compact subgroup.

In the convergence half-space, both denominators are nonzero and the values
of the presentation are the weak integrals. The compact integral comparison
equates these values on the transported sections. Multiplying by the two
denominators gives the claimed equality there. Both sides are polynomial
vector families on the original character space because the slice inclusion
and parameter difference pull back regular functions. Every algebraic linear
functional of such a family is a single regular scalar evaluation, which is
entire in the complex parameters. The identity theorem extends the tested
equality from the nonempty open half-space, and algebraic dual separation
recovers the vector equality even where one of the denominators vanishes.
