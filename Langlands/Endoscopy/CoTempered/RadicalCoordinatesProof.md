# Proof of the common radical test

`MainDiagram.radicalCoordinates` proves `RadicalCoordinatesStatement`.
The refinement contains the maximal radical $N$. The intersection of $N$
with $w N w^{-1}$ is trivial by disjointness from the larger
$w N_0 w^{-1}$. Thus the quotient map out of $N$ has continuous inverse
obtained by lifting the identity. Composing this homeomorphism with the
one in `radicalComparison` gives the refined chart on the very same $N$.
The two quotient measures are pushforwards, and the representative
formula of `radicalComparison` gives transport between them.

For each chart `realizes_one` first descends the integrand. Indeed the
source section is left invariant under its radical by the transformation
law, triviality of the half modulus there, and triviality of the Levi
projection there. Thus multiplying a representative on the left by a
member of the intersection does not change the integrand. The measurable
equivalence of the chart transports the smooth weak integral including
scalar integrability. Its pullback at $x$ has integrand
$u\mapsto f(w^{-1}ux)$. Taking $x=1$ proves necessity. For sufficiency,
apply the identity test to the right translate by $x$ and use equivariance
of $J$ to recover the required output at $x$.
