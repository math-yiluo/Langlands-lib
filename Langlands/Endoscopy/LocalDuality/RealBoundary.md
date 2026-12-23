# The sign of the real quadratic norm boundary

Let $E$ be a quadratic field over $\mathbf R$, $T$ the norm-one torus and $\tau:E\hookrightarrow\mathbf C$ an embedding. Write $s$ for [the fixed dual point](QuadraticKappa.md) which sends a cocharacter of coordinate $n$ to $(-1)^n$. For any $t\in\mathbf R^\times$ and $c=\partial t$, `hasRealNormValue_iff_sign` proves

$$
 \operatorname{HasRealNormValue}(E,s,c,v)\quad\Longleftrightarrow\quad
 v=\begin{cases}1 & t>0,\\-1 & t<0.\end{cases}
$$

This computes the [cyclic cocharacter formula](RealQuadraticPairing.md) for the pairing used in T. Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*, Examples 3.4 and 3.14, Remark 3.27, (3.5.1) and Example 3.37, pp. 61, 65, 69–70 and 74 (`singapore-endoscopy-beyond-2024`, PDF pp. 74, 78, 82–83 and 87). The explicit representative and proof below come from the quadratic norm sequence.

The embedding is surjective by dimension. Hence conjugation interchanges the embeddings, and the norm is the complex norm squared. Conversely every positive number is the norm of a real scalar. The [norm boundary isomorphism](NormBoundaryProof.md) now gives `real_normBoundary_iff`, identifying the fibre over $c$ with all real units of the same sign as $t$.

At conjugation the $\tau$-coordinate of the [boundary cocycle](QuadraticCocycle.md) of $r$ is $r$ itself. The coordinate is injective on norm-one points, and a cocycle takes the value one at the identity. Thus `real_boundary_of_coordinate` shows that any representative with coordinate $r$ at conjugation gives the boundary of $r$.

A witness to the cyclic formula evaluates a cocharacter at $-1$. Its [point coordinate](QuadraticInvolution.md) and its value under $s$ are both $(-1)^n$. Applying the preceding result to this sign forces it to be the sign of $t$. Conversely `realBoundaryCocharacter` selects coordinate zero for positive $t$ and one for negative $t$. Conjugation negates the cocharacter. Its evaluation at $-1$ equals the value at conjugation of the boundary cocycle of the sign of $t$, which represents $c$. This gives the required witness.
