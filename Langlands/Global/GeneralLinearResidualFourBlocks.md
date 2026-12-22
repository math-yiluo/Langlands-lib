# Four-block packet exponents

For a packet evaluation `H` with four blocks, `H.four_pattern` proves
`HasFourBlockPattern s` if `datumNormTwists F S s` fails to have residual
Speh shape. In the original source order the possibilities are

* $(1/2,1/2,-1/2,-1/2)$,
* $(r,r-1,1-r,-r)$ with $r$ real and $1/2<r\le 1$.

These are necessary conditions. The result does not assert that either
configuration occurs in the discrete spectrum.

## Derivation

This is a consequence of the packet estimates. In the absence of successive
matching unit gaps, `repeated_of_no_successive` supplies two copies of each
of two levels differing by one, in order. The zero complex sum fixes both
levels, giving the first possibility by `HasRepeatedHalfStep.four`.

Otherwise `speh_of_large` bounds every real part in absolute value by one.
When the two gaps share a position, their real parts must therefore run
through $1,0,-1$. The fourth real part is zero by the sum. The strict
signs at the first and last positions force these to be the endpoints of
the chain. The two middle entries must coincide even as complex numbers,
since otherwise the labelled exponents are regular and
`speh_of_ordered_regular` gives Speh shape. Thus we have unit gaps at
positions $(0,1)$ and $(2,3)$, just as when the two successive gaps are
disjoint.

With these gaps the zero sum gives $(z,z-1,1-z,-z)$. The penultimate
bound gives $\Re z>1/2$, so $-z$ is the only entry of real part $-\Re z$.
The reflection of $z$ must be this entry, hence $z$ is real. The absolute
bound gives the upper endpoint one.
