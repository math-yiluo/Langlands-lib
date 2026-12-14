# Counting subsets of paired weights

For an indexed family of weights $\alpha_i$, take a second copy carrying weights $-\alpha_i$. The unsigned sum over subsets counts all cochain directions. The alternating sum, multiplied by $(-1)^q$ for $q$ pairs, gives the Euler count normalized for concentration in degree $q$.

The proof inserts both copies of a new index into a finite set and splits its power set twice. Selecting both or neither adds zero weight. Selecting just one adds $\alpha_i$ or $-\alpha_i$. This gives the `pairedSum` recursion in the unsigned case. In the normalized alternating case the two zero shifts have negative signs and the two single shifts have positive signs, giving `pairedEuler`.

For a quotient basis with the indicated weights, the relative cochain dimension in each degree is a sum of coefficient weight dimensions over subsets of the corresponding size. Grouping by size proves `total_rank_paired` for a degree cutoff at least the size of the quotient basis. `cohomology_rank_paired` uses the relative Euler identity, assuming finite coefficient weight spaces, zero cochains one degree above the cutoff and vanishing cohomology outside the degree equal to the number of pairs. In that case the normalized alternating count is the sum of the cohomology dimensions through the cutoff.
