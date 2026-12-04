# The completed branch algebra and its rational residues

Let $A\to B$ be a map of $k$-algebras with $A$ Noetherian and $B$ finite
as an $A$-module. Let $p$ be the kernel of a $k$-algebra map $A\to k$,
and let $C$ be the completion of the local ring $A_p$ at its maximal
ideal. Because $A$ is Noetherian, completion of the finite $A$-algebra
$B$ identifies $C\otimes_A B$ with the product of the completions of the
localizations of $B$ at the finitely many primes above $p$. Suppose in
addition that each of these localizations is a discrete valuation ring
and that each prime above $p$ is the kernel of a $k$-algebra map $B\to k$.
Then each completed localization is isomorphic to the power series ring
$k[[t]]$, and `exists_primeLocalCompletion_branchModel` gives a
$k$-algebra isomorphism of $C\otimes_A B$ with the product of these
power series rings.

Each original rational evaluation extends to its localization and
completion. Two $k$-algebra maps from a local $k$-algebra to $k$ agree,
because their kernels are both the maximal ideal and they send every
base scalar to itself. This identifies the original evaluations with
constant coefficients in the branch discs, and shows that the
restriction of every branch evaluation to $C$ is its rational residue.
An original function with nonzero image in a branch localization stays
nonzero in the corresponding completed disc, since the DVR injects into
its completion. [Stacks Project, Tag 07N9](https://stacks.math.columbia.edu/tag/07N9)
