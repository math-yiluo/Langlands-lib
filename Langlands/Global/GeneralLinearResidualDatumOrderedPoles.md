# Counting unit walls through an ordered packet evaluation

`matchedUnitPairs` consists of pairs $i<j$ with $L_i=L_j$ and $s_i-s_j=1$.
`HasDatumPacketEvaluation.ordered_pole_count` proves that for a packet
evaluation with nonincreasing real parts and the source labels, this set
has at least $b-1$ elements. The count is of possible pole factors. It makes
no assertion that each such factor gives a genuine pole.

## The dimension obstruction

On an interval chart with $k$ intervals, suppose the real centres of the
approaching planes are $(1+T^{-1})r$, $T\ge1$, their slots have real parts
$(1+T^{-1})\Re s$, and $\Im s$ comes from an imaginary centre. Suppose the
coefficients satisfy `HasScaledSegments` with scale power $q<k-1$ and
polynomial degree $N$. Then `HasScaledSegments.concentration` puts the
fixed far-plane kernel in `concentrationGram` for power $k+N$ and a suitable
exponential factor.

Indeed, the profile factors are bounded uniformly by `laplaceWeight_strip`
at order zero along the segment from $r$ to $2r$. For $r=0$ one may use
any unit direction since the dimension is positive. The weighted coefficients
retain the same growth, and are integrable on each plane by regularity and
`integrable_weightedPlaneKernel`. Regular contour shift expresses the fixed
kernel as a finite sum of these moving integrals. Use `tendsto_concentrationMass`
for each integral and `mem_concentrationGram_of_planeEntries` for the sum.

## Application to the datum

`HasDominantBounds.pole_count` applies finite height differences to all
increasing equally labelled pairs with $s_i-s_j\ne1$. They can be chosen
so that the multiplier is nonzero at $s$. By `HasDominantBounds.scaled_segments`
the scale power for the multiplied kernel equals the number of remaining
pairs. If this were below $k-1$, the dimension obstruction would apply.
The submodule is stable under second translations, so
`exists_gram_of_wallMultiplier` would give a Gram kernel in that submodule
still having the original height evaluation. This contradicts
`not_mem_concentrationGram`.

For the actual evaluation, `equalRanks` and `sum_eq_zero` put both parts
of the exponent in the singleton centre space. The initial pairing formula
and the inversion continuation from `cuspidalPairGrowth` give the required
Gram formula, dominant bounds and a far plane with gaps greater than two.
Taking the singleton chart makes $k=b$. The argument allows repeated
exponents and requires the given real parts to be ordered.
