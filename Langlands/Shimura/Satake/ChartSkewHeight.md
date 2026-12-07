# Product coordinates by positive height

The theorem `chartSkewHeightDecomposition` proves `ChartSkewHeightStatement c`. Elements of
`ChartSkewUpper c` are strictly upper triangular families of matrices (depth one) that
the chart involution sends to their negatives. For `d : Fin n`, the projection
`chartHeightProject d` keeps the entries in positions \((i,j)\) with \(j=i+d+1\) and
sets all other entries to zero.

1. The projection to each height commutes with the chart involution
   (`chartHeightProject_involution`). By `c.involution_eq` the involution reverses both
   matrix indices, and \(\operatorname{rev}(i)=\operatorname{rev}(j)+d+1\) holds exactly
   when \(j=i+d+1\). Hence the projection of a skew element is skew, and it lies in
   `chartSkewHeight c d`.
2. The inverse map sums the blocks. A finite sum of strictly upper triangular matrices is
   strictly upper triangular, and since the involution is additive, a sum of skew blocks is
   skew. Every strictly upper triangular entry \((i,j)\) occurs in exactly one block, at
   height \(j-i-1\), and the entries on or below the diagonal vanish on both sides. So the
   two maps are mutually inverse.
3. Each projection is continuous entrywise, and the finite sum is continuous, so the
   bijection is a homeomorphism. Its coordinate at `d` is `chartHeightProject d` by
   definition.
4. Suppose the blocks of \(X\) and \(Y\) agree at all heights \(k<d\). A strictly upper
   triangular entry \((i,j)\) with \(j-i<d+1\) lies in the block of height \(k=j-i-1<d\),
   so the entries of \(X\) and \(Y\) there agree. Entries on or below the diagonal of both
   vanish. Hence \(X-Y\) has depth \(d+1\). Conversely, if \(X-Y\) has depth \(d+1\), every
   entry in a block of height \(k<d\) satisfies \(j-i=k+1<d+1\), so it vanishes in
   \(X-Y\) and the two blocks agree.

The proof uses only the hypotheses of the statement. The chart involution enters only
through `c.involution_eq`.
