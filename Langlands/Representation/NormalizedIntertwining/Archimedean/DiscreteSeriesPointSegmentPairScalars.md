# Scalar cancellation for a pair of character segments

Mœglin and Waldspurger, *Le spectre résiduel de GL(n)* (1989), §I.7,
printed pp. 625–626, compute the normalizing factor and the unnormalized
pole factor for a swap of two determinant characters. Write the segment
lengths as \(r+1\) and \(s+1\), the difference of the centers as \(u\),
and the reciprocal singleton L-factor as \(D\). For
\(f(i)=D(u-(r+s)/2+i)\), the two rectangular products use
\(f(i+j)\) and \(f(i+j+1)\).

`DiscreteSeriesSegmentPairScalarCancellationStatement` cross-multiplies
these products with their boundary products. The proof multiplies the
identity obtained by splitting each row at its first and last factors.
Exchanging the two finite products allows the row direction to follow
the longer segment. For the function \(f\) above, the low boundary is
`segmentPairRegularizer` and the high boundary is
`segmentPairReducedDenominator`.

The real part of \(u-(r+s)/2+\max(r,s)\) is the greater of the
corresponding endpoint differences. For unseparated endpoints, this
maximum exceeds \(-1\), so adding \(1+i\) puts each argument in the
open right half-plane. `segmentPairReducedDenominator_ne_zero` applies
this bound to a reciprocal factor that is nonzero on that half-plane.
