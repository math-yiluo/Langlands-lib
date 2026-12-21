# Recognizing a quadratic norm boundary in one coordinate

Let $E/F$ be a quadratic extension in characteristic zero, let $K$ be a
separable closure of $F$, and fix $\tau:E\to K$ over $F$. For $t\in F^\times$,
`quadraticNormLift` is the geometric point of the Weil restriction of
$\mathbf G_m$ whose coordinate at $\tau$ is $1$ and whose other coordinate
is $t$. Its norm is $t$. The definition assigns $t$ at every embedding other
than $\tau$ and uses the degree assumption only in the norm calculation.

`isNormBoundary_of_splitWeilPoint` applies to a locally constant cocycle $z$
representing a class $c$ on the norm-one torus. If the $\tau$-coordinate of
$z(\sigma)$ in the Weil restriction is $1$ for $\sigma^{-1}\tau=\tau$ and $t$
otherwise, then `IsNormBoundary F E K t c` holds.

## Derivation

This is a coordinate calculation for the connecting map of
`Langlands.Endoscopy.LocalDuality.NormBoundary`. The equivalence
`splitWeilPoint` composes `WeilGm.affineUnitsEquiv` with `unitEmbeddingEquiv`.
The action permutes the embeddings by inverse precomposition and acts on each
value by the field automorphism. The tensor norm is the product of the two
coordinates by `tensorNormUnits_eq_prod`. Thus the norm and the coordinate at
$\tau$ determine a point by cancellation.

For the lift $w$ just defined, the coordinate of $w^{-1}\sigma(w)$ at $\tau$
is the stated value, since $\sigma$ fixes rational units. Its norm is $1$ by
equivariance. The norm of the included $z(\sigma)$ is also $1$, by
`WeilGm.norm_affineUnits` and the kernel description of the norm-one torus.
Hence these two geometric points coincide for each $\sigma$, which gives the
boundary with the indicated orientation.
