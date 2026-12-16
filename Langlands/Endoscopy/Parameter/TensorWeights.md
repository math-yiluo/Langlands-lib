# Constituents in a product basis

The definition of $r$ in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §4.1, pp. 80–81,
uses the irreducible constituents at the simultaneous norm diagonals of the
two $\mathrm{SL}_2$ factors. The following linear algebra computes those
constituents when one factor of a tensor product acts diagonally. It applies
more generally to continuous finite-dimensional complex representations
of a group with a topology.

`weilConstituents_pi` transports an equivariant linear isomorphism onto a
finite product to an equality of multisets. The exact Grothendieck group
identity for the product gives the sum formula for integral coefficients
by injectivity of realization. Comparing each multiplicity after casting
to the integers then gives multiset equality. Semisimplicity is unnecessary.

`tensorSlices m n` sends a vector in $\mathbb C^{mn}$ to its $n$ columns of
length $m$, using the product basis ordered by `finProdFinEquiv`.
In `matrixConstituents_tensor` the matrix at $w$ has entries
$\rho(w)_{ij}\delta_{rs}\xi_r(w)$ for continuous characters $\xi_r$.
Reindexing the matrix-vector product by pairs and summing over $s$ gives
$\xi_r(w)\rho(w)$ on column $r$. The product formula and the twist law
`weilConstituents_twist` give the sum over $r$ of all twists of the
constituents of $\rho$. Repeated weights and constituents retain their
multiplicities. The continuity of both matrix representations is explicit.
