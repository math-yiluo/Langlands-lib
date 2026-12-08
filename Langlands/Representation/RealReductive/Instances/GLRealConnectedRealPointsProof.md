# Connected real points of \(\mathrm{GL}_n(\mathbb R)\)

`glRealConnectedRealPoints` proves `GLRealConnectedRealPointsStatement` for every
natural number \(n\). The embedding into the units of the matrix algebra is
the identity, and the hull is the full group of units.

The unit group is open in the real matrix space, and the resulting open
embedding makes the hull locally connected. Its identity component is open, so
its image in the matrix space contains a neighborhood of the identity matrix.
Any polynomial function that vanishes on the identity component therefore
vanishes near the identity matrix. The polynomial function is real analytic on
the whole matrix space by
`analyticOnNhd_comp_of_mem_polynomialFunctions`. Analytic uniqueness on that
connected space makes it vanish on every matrix, in particular on all elements
of the hull.

The matrix group is the real general-linear example in Wallach, *Real Reductive
Groups I* (1988), §2.1.2. The proof establishes the polynomial-vanishing
condition directly in the real matrix space.
