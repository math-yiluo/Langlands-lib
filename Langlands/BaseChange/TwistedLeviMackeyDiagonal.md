# Descent on the filtration by block length

`leviDescentMultiplicity` counts the relative geometric cells whose further source refinement is equal to that source. `leviDescentMultiplicity_ne_zero` uses the identity cell on the diagonal. Its natural-number count is positive and has nonzero image in \(\mathbb C\).

`leviDescent_sub_multiplicity_mem_filtration` starts on a generator of the source piece. For a whole-source cell, the relative Jacquet quotient is the original inducing pair up to a twist-compatible equivalence. Each other source refinement has strictly more blocks. Its Jacquet pair is admissible and of finite length, so induction places the trace in the deeper piece by `relInduced_twistedDistribution_mem_span`. The proof expresses the difference from the multiplicity times the input as the sum of the cell traces with the whole-source terms subtracted. Linearity extends this inclusion to the span of the generators.

This is the filtration computation in Rogawski (1988), Lemma 8.2(a) and §9, and Bernstein–Deligne–Kazhdan (1986), §5.5, using the unnormalized relative functors on the given Levi products.
