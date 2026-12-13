# Translation with a middle real block

`MixedTranslation.realMixedSegmentTranslation` gives the version of the projection calculation of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, I.7, pp. 631–633, with inner parameter zero. It treats the flag of sizes $r,s,r$ in grades $1,0,-1$. Coordinate reversal exchanges the two outer blocks and preserves the middle block.

Suppose $|b-b'|\le t$. For the matrix parabolic and block diagonal projection, assume an inducing line whose Lie character on the three blocks has diagonal coefficients with real parts

$$
b-t-m+\tfrac{s+1}{2},\qquad b'-\tfrac{s-1}{2},\qquad b+t+m-r-\tfrac{s-1}{2}.
$$

Given cohomological inductions from that line and its extremal twist in the same degree, the latter realizes the generalized central character summand in the tensor of the former with the exterior translation tensor of degree $r$ and multiplicity $m$. The character is the normalized one for the diagonal coefficients corrected by the extremal weight and shifted by minus the ambient $\rho$. The result assumes the induction witnesses and makes no irreducibility assertion.

The first and last $r$ coordinates are the exterior subsets. Their signed indicator equals the grade. Reading each block backwards and subtracting $\rho$ gives descending strings with heads $b+t+m,b',b-t-m$ and corrections $-m,0,m$. To use the four-string calculation, `strings` inserts a second middle string $b'-j$ on extra coordinates with correction zero. This appends identical entries to the two multisets compared in the exclusion argument. The extra string satisfies the padding alternative in `StringReversesBlock`. These computations give `RealSegmentTranslationData` with inner parameter and inner shift zero, so `realSegmentTensorProjection_extremal` gives the result.
