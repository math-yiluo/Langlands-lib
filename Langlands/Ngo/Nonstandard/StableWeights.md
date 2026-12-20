# Graded stable Frobenius on scheme torsors

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§8.8.3–5, uses the
smooth proper locus and compares the stable traces over all extensions.
This module proves a degreewise consequence for separated schemes of
finite type with finite type commutative group actions over a finite field
$k$. The geometric hypotheses for the application to Hitchin fibers remain
to be supplied.

`stableCharpoly` takes the characteristic polynomial of `stableFrobenius`
in each integer degree on the translation invariants in geometric compactly
supported cohomology. The coefficient field is $\overline{\mathbb Q}_\ell$.
`stable_finite` and `stable_bounded` use `geometricCompact` and passage to
subspaces to establish finite dimensionality and vanishing outside finitely
many degrees.

`HasCompactWeights` requires that every geometric Frobenius eigenvalue $c$
on the **full** compactly supported cohomology in degree $i$ satisfy
$|j(c)|=(\#k)^{i/2}$ for a specified field isomorphism $j$ to $\mathbb C$.
The proof of `stableCharpoly_weight` lifts a complex root through $j$ to an
eigenvalue on the invariant subspace. Its eigenvector stays nonzero in the
full space and the defining restriction identity for `stableFrobenius` makes
it an eigenvector there. Thus the weight condition passes to every root on
the stable part.

`stableCharpoly_eq_of_tail` now applies `gradedCharpoly_eq_of_weights` to
eventually equal alternating stable power traces. On two geometric torsors
with a finite surjective homomorphism between neutral groups,
`stableCharpoly_eq_of_torsors` obtains this equality for all positive powers
from the point counts. Both results require the compact weight condition for
the same $j$. Finally `stable_trace_pow_eq` gives every individual power
trace from the graded polynomial equality, without a purity assumption.
These statements concern the operators at a single finite-field point.

For two smooth proper torsors of fixed dimensions,
`stableCharpoly_eq_of_smooth_proper` uses `hasCompactWeights_of_smooth_proper`
from `Counting.CompactPurity` with a common choice of complex coefficient
identification. This yields the graded polynomial equality directly from the
torsor conditions and the finite surjective homomorphism on neutral groups.
