# Singleton contour expansion on the ordered chamber

`HasDominantContinuation` combines `HasBlockContinuation` for every
coefficient with `HasDominantBounds` for the labels of the source datum.
The first condition relates the coefficients to the Gram integral at a
sufficiently regular base and controls them on the imaginary plane.
The second controls their holomorphic numerators after clearing factors
$s_j-s_h-1$ for $j<h$ of the same label.

For a singleton path with strictly decreasing centres at every level and
cluster diameter less than $\eta\leq 1/2$, `HasDominantBounds.path`
identifies the difference between the grouped entries at level $t<b$ and
at the imaginary plane with the total of the jumps for $j<t$.
The moving segments stay strictly ordered, so `HasDominantBounds.tube`
applies. At level zero every real gap is at most $1/2$.
`HasDominantBounds.close` proves the last equality needed by
`groupedEntry_eq_path_residues_of_close` even though the imaginary plane
lies on the chamber boundary.

Each jump is independent of the choices used to represent it.
The difference of the endpoints in Euclidean coordinates is $ru$, where
$r>0$ and $\|u\|=1$. It determines the length and the direction, hence
also the speed of the crossing gap. `joinedBlockEntry_eq` then gives
equality on any two crossing charts. Summation gives uniqueness of the
total for the fixed path.

`HasHigherDatumContourExpansion.of_dominantContinuation` uses
`exists_orderedInitialPath` at level $b-1$. The imaginary term belongs to
the interval Gram span by `blockSum_zero_mem`. With distinct source labels
there are no jumps. With repeated labels the hypothesis concerns membership
of their **sum** before any further deformation of the raised charts.
The result is conditional on the continuation estimates and this membership.
