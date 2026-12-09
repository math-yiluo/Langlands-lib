# Derivative bounds up to the angle chamber walls

The chamber of a tuple of permutations consists of angle vectors with
strictly increasing coordinates in the indicated order in each factor.
Sorting places every vector with positive within-factor gaps in such
a chamber.

Suppose all angular derivatives of a function on the ball of radius
\(r+n\) satisfy inverse-gap estimates with one exponent \(N\). The
constants in the estimates can depend on the derivative order. Then
each angular derivative is uniformly bounded in all chambers in the
ball of radius \(r\).

For an angle vector in a chamber, choose the inward direction \(v\)
whose coordinates are the integer ranks in that chamber's ordering.
Its norm is at most \(n\), and at \(\theta+t v\) the gaps are at least
\(t\) for \(0<t\leq 1\). Restrict the derivative of interest to this
ray. Its \(k\)-th derivative is bounded by the norm of the angular
derivative of order \(k\) higher, times \(\|v\|^k\).

Evaluate the one-variable Taylor polynomial of order \(N\) at
\(x\in(0,1]\) while moving its center \(t\) from \(x\) to \(1\).
The derivative with respect to the center contains \((x-t)^N/N!\).
The bound \(|x-t|\le t\) cancels the growth \(t^{-N}\). The mean-value
estimate bounds the difference from the Taylor polynomial at center
\(1\) uniformly as \(x\) approaches zero. The jet at center \(1\) is
uniformly bounded by the gap estimate with gap \(1\). Continuity at
the initial angle now gives the claimed bound.

This is an inward-ray version of the removal of singular divisor
bounds in the proof of the Cartan derivative estimate.
[Harish-Chandra, *Fourier Transforms on a Semisimple Lie Algebra I*, Theorem 2, pp. 207–210](https://doi.org/10.2307/2372680)
