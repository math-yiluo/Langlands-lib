# Active labels in a Hecke combination

For a finite set $s$ of ordinary away labels, `activeLabels` selects the elements of $s$ at which the combined Hecke function is nonzero. This accounts for cancellation among labels representing the same double coset. The definition uses `awayHeckeCombinationTest` from `HarrisKottwitzPointCountTerms`.

`awayDoubleCosetTest_indicator` identifies the single correspondence test at $x$ with the indicator of equality of the double cosets of $g$ and $x$. Hence `awayTest_sum_fibre` recovers the combined value at $x$ as the sum of the embedded weights in that fibre.

`sum_activeLabels` partitions the original finite sum by double coset. It applies to a weighted sum whenever the factor multiplying the weight is constant on each fibre of total coefficient zero. On such a fibre this factor can be taken outside the sum, giving zero. Every other fibre is retained in full. Applying this argument to the individual indicator functions gives `awayTest_sum_active` for the combined test itself.
