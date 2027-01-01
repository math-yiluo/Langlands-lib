# The standard inclusion of pinned complex dual groups

Kaletha, *On L-embeddings and double covers of tori over local fields*,
Amer. J. Math. **148** (2026), §6.2, p. 1280, places the dual Levi inside
the pinned dual group using the common maximal torus and the inherited
pinning. See `kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`.

`LeviDualInclusionStatement` expresses this choice in two given faithful
matrix realizations. The split pairings $P,R$ for $S$ have the same integral
pairing, and the index embedding $e$ respects roots and coroots and sends
simples to simples. On dualizing, a simple coroot of $P$ selects the same
simple coroot of $R$ via $e$. These are the simple roots on the dual side.
This is the adapted position used here. No inference from mere containment
of Borel subgroups is required.

For any two pinned complex dual groups of these based data, there is a
closed immersion $j$ from the smaller into the larger. It represents the
centralizer of a cocharacter of the pinned ambient torus whose zero roots
are exactly the indicated subsystem. The injective continuous homomorphism
$h$ of the matrix dual groups agrees with $j$ on every complex point.
It takes the matrix of each common dual torus point to its ambient matrix,
and sends each normalized simple-root matrix to the corresponding ambient
one at the same additive parameter. The conclusion includes membership in
the smaller matrix dual for the arguments of $h$ in these formulas.

This formulation follows by applying the standard Levi construction to
the flipped data and identifying its inherited pinning with the specified
smaller model by the pinned isomorphism theorem. The matrix realizations may
have different dimensions. Only their dual subgroups are compared here.
The Weil actions and their twist are separate from this inclusion.
