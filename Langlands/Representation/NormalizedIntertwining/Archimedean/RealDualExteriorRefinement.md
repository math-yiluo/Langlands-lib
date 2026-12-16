# The fine induction over the two endpoint cuts

Let $\delta$ be an irreducible admissible real block of rank two and let
$I$ be a centered segment quotient on $k+1$ copies of $\delta$.
`realDualExteriorRefinement` gives surjections from the induction on
$k+2$ copies, with exponents descending from $(k+1)/2$ to $-(k+1)/2$,
to both of the following inductions.

* The first has $\delta$ at $(k+1)/2$ followed by $I$ at $-1/2$.
* The second has $I$ at $1/2$ followed by $\delta$ at $-(k+1)/2$.

These are the intermediate maps in `CenteredSegmentTopFusion` and
`CenteredSegmentBottomFusion`. The statement here stops at the two partial
inductions and requires no full segment quotient or discrete parameter.

The common proof `refineCut` uses the inner quotient maps in
`refinementSurjections` and identifies the flattened data by
`inducingData_heq_of_labels`. For the first cut the position of entry $j$
of block $i$ is $i+j$. For the second cut the offsets are $0$ and $k+1$.
In both cases adding the outer shift to the inner descending exponent gives
the full descending exponent at that position. Transport along the resulting
equality of data preserves surjectivity.
