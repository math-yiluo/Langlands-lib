# Discrete support in the factors of a twisted Levi representation

The theorem applies to an irreducible admissible Levi pair whose trace is
outside the properly induced span. It takes a stable external tensor
factorization and the supercuspidal supports of the lifted factors. At every
block it produces a representative of the given support with an invariant
unramified twist that is σ-discrete.

Schur's lemma expresses the original trace as a multiple of the trace with the
tensor twisting operator. If a factor trace belonged to the properly induced
span, the product trace would belong to the relative proper-induction span by
`twistedDistribution_external_mem_leviProperInducedSpan`. The lift of each
factor has the same twisted trace by conjugation. Every proper-induction
generator with larger carrier can be realized at the original carrier universe
by `twistedDistribution_mem_sigmaProperInducedSpan_of_separable`. Separability
of the inducing Levi follows from second countability of its general linear
factors. Thus each lifted factor trace is outside its proper-induction span,
and the one-factor extraction supplies the desired discrete twist at the
specified support.

This is a blockwise form of the passage from a discrete pair to essentially
tempered inducing data used in Rogawski, *Trace Paley–Wiener theorem in the
twisted case* (1988), §10, Lemma 10.2 and Proposition 10.3.
