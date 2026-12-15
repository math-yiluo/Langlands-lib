# Two spectral strings for the single complex Levi

`SingleTranslation.realDiagonalPairedSpectrum` assumes a real block of rank $2r$ with $r>0$ whose compact-finite module is cohomologically induced from a scalar line in the paired parabolic for the single complex Levi. The two diagonal scalars have real parts $b-t+1/2$ and $b+t-r+1/2$. The parabolic and its projection are specified in the paired frame, in which the tensor coefficient has a bounded weight basis with exterior counts $c$ and bound $m$.

For each character in the central support of this tensor, restore the shift $s$ and take the real parts with multiplicities. They form two strings

$$b+\Re(s)+t+v_1(i)-i,\qquad b+\Re(s)-t+v_0(i)-i,\qquad 0\le i<r.$$

The corrections are weakly decreasing, with $v_1(i)\ge -m$ and $v_0(i)\le m$. Their negative parts sum to at most $c.2$, and their total is $c.1-c.2$. This is `RealDiagonalTensorSpectrum` with zero padding.

The proof specializes `realDiagonalWeightSupport`. The two grading values order the blocks of `SingleTranslation.shape`. Changing the pairing preserves the character, so equality of characters yields equality of shifted multisets by `realPairedNormalizedCharacter_eq_iff`. Read the second block backwards and then the first backwards. The two reversals make the corrections decreasing. The same reindexing of finite sums preserves both bounds on sums, and expanding the ambient $ρ$ gives the displayed strings. This calculation uses the paired indexing of `RealSingleSegmentTranslation`.
