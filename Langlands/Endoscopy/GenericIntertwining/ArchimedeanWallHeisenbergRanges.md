# Full ray spaces for the two logarithmic ranges

For a unitary triple $(i,j,i^*)$, `direction` is the normalized ray of the diagonal functional `shortRoot`. With a split shape and a root model for a unitary Levi of injective level, `range_upper` and `range_lower` identify the two real linear ranges with the full ray spaces of `direction` and its negative.

The short plane and the central line already lie in the positive ray space by `upper_mem_raySpace`. For the converse, take a root $\gamma$ on this ray. Equality of normalized covectors gives a positive proportionality factor $r$. By `mem_root_iff`, each nonzero entry in position $(k,l)$ of a matrix of root $\gamma$ satisfies

$$y_k-y_l=r y_i$$

on every integral split cocharacter. The restricted coordinate functions vanish off the split center, so their corresponding identity holds on the whole lattice. At $e_i-e_{i^*}$ the left side is an integer between $-2$ and $2$, and the right side is $r$. Thus $r=1$ or $2$. The two support tests of `HeisenbergSupport` force $(k,l)$ to be one of $(i,j),(j,i^*),(i,i^*)$. By `mem_range_upper` each such root space lies in the range. Taking their sum finishes the upper calculation.

Negative conjugate transpose carries one range to the other, interchanges the ray spaces, and squares to the identity. This gives the lower equality. For chambers crossing this ray, `WeylLift.crossing_spaces` identifies the two inversion spaces. `chart_crossing` then uses `chart_of_ranges` to supply a coordinate chart for the weighted entry bases, given the standard matrix reading and the specified diagonal split matrix.
