# The relative Jacquet calculation for adjacent blocks

In the covered Levi obtained by merging two adjacent blocks of the uniform
shape, the geometric filtration of the full uniform Jacquet module has two
surviving grades. The identity gives the inducing module and the transposition
gives its conjugate by the block swap. The relative length calculation applies
when these two inducing words are inequivalent.

Every proper nonzero invariant subspace of the relative induction has the
identity word as its normalized Jacquet module, and its quotient has the
swapped word. If the Jacquet module of an invariant subspace contains the
swapped word, the invariant subspace is the full relative induction. This is
the local calculation used when sorting the words of a segment Jacquet module.

In the Lean file, `kpUniformAdjacentSwap_normalizes` shows that the lift of the
adjacent block swap normalizes the uniform covered Levi, and
`kpAdjacentSwappedWord` is the conjugate of the inducing module by it. For an
irreducible cuspidal inducing module not equivalent to its swapped word,
`kpAdjacentRelativeJacquet_of_proper_subrepresentation` gives the
irreducibility and Jacquet modules of a proper nonzero invariant subspace and
its quotient, and `kpAdjacentRelativeJacquet_subrepresentation_eq_top` the
filling statement. `kpAdjacentRelativeJacquet_of_constituents` restates the
calculation for an irreducible subrepresentation and an irreducible quotient
of a reducible relative induction.
