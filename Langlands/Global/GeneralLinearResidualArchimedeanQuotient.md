# Entire quotients given on a right half-plane

The rank-one intertwining integrals are initially computed for large
real part. Their Gamma factor expressions motivate the following internal
criterion for `HasRightQuotientGrowth`.

`HasStripQuotientExtension f` means that $Df=N$ for $\Re z>A$, with $D$
nonvanishing there. Both $D$ and $N$ must be entire and have exponential
growth on vertical strips in the sense of `HasStripExponentialGrowth`.
The definition places no condition on the supplied values of $f$ to the
left of that half-plane. In particular, it applies to integral formulas
without assigning any significance to their values outside convergence.

## Operations

Take products of denominators and the larger threshold for sums and
products. Precomposition with $z\mapsto(z+d)/c$ for $c>0$ replaces the
threshold by $cA-\Re d$ and preserves strip growth by
`HasStripExponentialGrowth.div_add`. The reciprocal Gamma function is
entire with the required bound by `hasStripExponentialGrowth_inv_Gamma`.
It also gives a denominator for Gamma itself since Gamma is nonzero on
the open right half-plane.

## Changing the presentation

Suppose $E f=M$ is the controlled presentation above and $D f=N$ holds
on another right half-plane, with $D,N$ entire. The identity theorem
extends $EN=DM$ from the intersection to all of $\mathbb C$. If $D$ is
nonzero somewhere, it is nonvanishing off a discrete set. On that
complement $E(D^{-1}N)=M$, giving `HasRightQuotientGrowth` with the
controlled denominator $E$. If $D$ vanishes identically, Lean's total
inverse makes $D^{-1}N$ the zero function and the same bound is immediate.
This last case only concerns the totalized expression.
