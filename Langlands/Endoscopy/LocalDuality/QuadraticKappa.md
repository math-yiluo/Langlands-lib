# The fixed dual point of a quadratic norm-one torus

For a quadratic extension $E/F$ of fields of characteristic zero and a
separable closure $K$ of $F$, let $T$ be the kernel of the norm from the
Weil restriction of $\mathbf G_m$ to $\mathbf G_m$. In
`Langlands.Endoscopy.LocalDuality`, `quadraticKappa` is the element
$s=-1$ of $\widehat T^\Gamma$ used for elliptic torus endoscopy of
$\mathrm{SL}_2$. See T. Kaletha, *Lectures on the Stable Trace Formula
with Emphasis on SL₂*, Example 3.14, p. 65, and Example 3.37, p. 74
(`singapore-endoscopy-beyond-2024`, PDF pp. 78 and 87, SHA-256
`4ecb5b7137ac4cb5ed7d544e3801c69232653837252c2787a475e8cf70096951`).

## Coordinates

The [sum-zero description](../../GroupScheme/Torus/WeilRestrictionNormOneCocharacters.md)
expresses $X_*(T_K)$ as the integer functions on the two $F$-embeddings
of $E$ in $K$ whose sum is zero. `quadraticCoordinate` evaluates at one
embedding $\tau$. This is an additive equivalence with $\mathbf Z$.
The other coordinate is forced by the sum condition, and the two values
$n,-n$ give a preimage of every $n$. The Galois action on functions
pulls back by the inverse permutation of embeddings, as recorded in
`quadraticCoordinate_action`.

## The two fixed characters

The character `quadraticKappa` takes a cocharacter with coordinate $n$ to
$(-1)^n\in\mathbf C^\times$. Since $(-1)^{-n}=(-1)^n$, this gives a
Galois-fixed point of the dual torus and is independent of $\tau$.
The coordinate-one cocharacter detects that the point is nontrivial.

To prove `quadraticKappa_cases`, take the other embedding and extend it
by normality to an automorphism of $K$, viewing $E$ inside $K$ via
$\tau$. Its inverse acts by negation on the lattice. A fixed character
therefore sends a generator to its own inverse. Its value is $1$ or
$-1$, and the values on all integer multiples follow by taking powers.
Hence every fixed point is the identity or `quadraticKappa`.
