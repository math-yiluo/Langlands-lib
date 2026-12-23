# Uniform losses on segments approaching ordered exponents

For an ordered real part $\Re s$, consider the segment of real slots from
$(1+T^{-1})\Re s$ to a fixed ordered plane $y$, where $T\ge1$.
Suppose $y$ has gaps at least two on all increasing equally labelled pairs
$P=$ `dominantPairs` $L$. Remove a subset $J\subseteq P$ of the walls by
`wallMultiplier`, requiring $s_i-s_j=1$ on $I=P\setminus J$.

`HasDominantBounds.scaled_segments` gives one family of coefficients
agreeing with the multiplied coefficients on the fixed plane. It satisfies
`HasScaledSegments` with $q=|I|$ and some $N$. This means that it is regular
on each segment in the sense of `HasRegularPlaneSegment`, and on all the
approaching planes it satisfies `HasScaledPlaneGrowth` with the same $q,N$.

The proof refines the cancellation argument of `HasDominantBounds.cancel`.
The whole family of segments lies in the ordered region with absolute real
parts bounded by $2\|s\|+\|y\|$ in slot coordinates. On each segment the
factors for $I$ have absolute value at least $T^{-1}$ by convexity of the
real gap inequality. Write the multiplier as the product of the factors for
$J$ and a bounded entire quotient using `wallMultiplier_factor`. Multiply
the cleared numerator by that quotient and divide by the factors for $I$.
This is holomorphic where the latter factors are nonzero, with uniform bound
$M A T^{|I|}(1+\|z\|)^N$ on the segments. All factors are nonzero on the
fixed plane, giving the claimed agreement there.

`HasDominantBounds.scaled_segments_factored` retains the formula on the
whole parameter space, including the convention for division by zero.
It gives the full clearing on an open neighbourhood of $s$, the entire
quotient, and the lower bound $T^{-|I|}$ on the denominator on the moving
planes. Keeping this common denominator explicit allows cancellation in
sums of the numerators.
