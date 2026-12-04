# The diagonal and multicross criteria for a finite curve extension

Let $A\to B$ be an injective map of $k$-algebras with $A$ Noetherian and
$B$ finite as an $A$-module. Let $p$ be the kernel of a $k$-algebra map
$A\to k$, and suppose the quotient $B/A$ is supported only at $p$.
Suppose the localizations of $B$ at the primes above $p$ are discrete
valuation rings, and each of these primes is the kernel of a $k$-algebra
map $B\to k$ extending the evaluation of $A$. In the completion at $p$,
the normalized branch algebra is a product of formal discs with these
rational residue maps. The diagonal residue condition passes to this
product and descends because the original quotient injects into the
completed quotient.

If the image consists of the tuples with diagonal residues, the complete
local ring is the corresponding multicross algebra. When the completed
local ring at $p$ is not regular there must be at least two branches,
since a single branch would identify the completed ring with the regular
power-series ring. `completed_multicross_iff_diagonalResidues` states the
equivalence under these hypotheses.

For the converse, choose a conductor element avoiding the contractions
of the branch generic primes. These contractions differ from $p$ by
incomparability for the finite algebra map. The element stays regular
on the product of completed discs, and its multiples still land in
the base algebra. The integral closure comparison for multicross rings
therefore identifies the completed image with the diagonal residue
subalgebra, giving the original diagonal condition by descent. This is the
equality case of [Stacks Project, Tag 0C1V](https://stacks.math.columbia.edu/tag/0C1V) and the
equivalence of (1) and (2) in [Stacks Project, Tag 0C1X](https://stacks.math.columbia.edu/tag/0C1X),
phrased for the image of the finite extension.
