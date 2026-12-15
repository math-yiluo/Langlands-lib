# Paired spectra with the positive parameter first

`SingleTranslation.realSingleSegmentSpectrum` assumes a scalar line realization by cohomological induction, with real diagonal entries $b+t+1/2$ and $b-t-r+1/2$ and the block diagonal Levi projection. Given a tensor coefficient with `RealDiagonalWeightBasis` for bound $m$ and counts $(P,D)$, the real spectrum after shift $s$ satisfies `RealDiagonalTensorSpectrum` with zero padding. Its two length-$r$ strings start before correction at $b+\Re s+t$ and $b+\Re s-t$.

`realDiagonalWeightSupport` gives a weight monotone within each half. Reversing the halves internally makes the corrections antitone. The first correction is bounded below by $-m$ and the second above by $m$. Reindexing the negative part and total sums gives the joint bound $D$ and total $P-D$. The formula for the strings follows by subtracting $\rho$ and taking real parts in `realDiagonalShiftedSupport_eq`.

For a complex character with exponent $z$ and weight $w$, put $r=k+1$ and $u=z+k/2$. The diagonal `positiveDiagonal` has entries
$$u+w/2+m+1/2,\qquad u-w/2-m-r+1/2.$$
`realPositiveSegmentStrings` computes the full complex multiset with the bottom correction of `RealSingleSegmentQuotient`. The dual subset contributes $-m$ in the first half and the ordinary subset $m$ in the second. After reversing the indices, the shifted strings therefore start at $u+s+w/2$ and $u+s-w/2$. The specialization at $m=0$ uses the uncorrected parameter.
