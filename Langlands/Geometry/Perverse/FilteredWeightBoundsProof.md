# Detecting weights on filtered perverse cohomology

`filteredWeightBounds` proves `FilteredWeightBoundsStatement`. The argument
uses the weight tests from `FilteredWeightTestProof` on each perverse
cohomology of the given complex $K$. It does not establish that these
objects admit weight filtrations.

Write $H_i={}^pH^i K$ and use perverse truncations throughout. Suppose
$\tau_{\le i}K$ has weights at most $w$. Its shift by $i$ has weights at
most $w+i$ and lies in perverse degrees at most zero. Applying
`perverseOrthogonality` to this shift shows that every map from its
lower truncation at zero to a perverse nonnegative object of weights
at least $v>w+i$ vanishes. That truncation is isomorphic to $H_i$ by
`shiftTruncLEIso` and the definition of perverse cohomology. The upper
weight test gives the bound $w+i$ on $H_i$.

By `gradedPieceIso` and the shift formula this gives the bound $w$ on
$H_i[-i]$. The inverse rotation of the truncation triangle for
$\tau_{\le i}K$ now gives the bound $w$ on $\tau_{\le i-1}K$ by extension
stability and stability under shift by $-1$. Starting above the perverse
amplitude of $K$, `descendFiltered` iterates this argument.

For the lower bound, start below the amplitude and apply the other
orthogonality and filtration tests to $(\tau_{\ge i}K)[i]$. Its upper
truncation at zero identifies with $H_i$ using `shiftTruncGEIso` and the
commutation isomorphism for the two truncations. `ascendFiltered` uses
the rotated triangle and stability under shift by $1$.

Conversely, `of_graded_factors` reconstructs each bound on the complex
and both families of truncations from the corresponding bounds on
$H_i[-i]$. Combining the two equivalences gives the purity criterion.
