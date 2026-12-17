# A dense smooth stratum for each simple perverse sheaf

Let $X$ have finite type over a finite field or its algebraic closure, with
$\ell$ invertible. For every simple object $K$ of the middle perverse heart,
`SimpleStratumStatement` gives a reduced irreducible closed subscheme
$i:Z\hookrightarrow X$ whose set of points is the closure of the locus of
nonzero geometric cohomology of $K$. There is a dense irreducible affine open
$j:U\hookrightarrow Z$, smooth of relative dimension $d$ over the field, and
a simple perverse sheaf $A$ on $U$ with

$$
A\simeq M[d],\qquad K\simeq i_*j_{!*} A.
$$

The first isomorphism is in the bounded constructible category. The sheaf
$M$ is `IrreducibleLisse` in the sense of `LisseHeart`. The second
isomorphism is in the perverse heart, with `pushHeart` for the closed direct
image and `IsOpenIntermediate` for the normalized intermediate extension.

This is the presentation direction of the description of simple objects in
Beilinson, Bernstein and Deligne, *Faisceaux pervers* (1982), 4.3.1–4,
pp. 112–113, specialized to the condensed coefficient model. The internal
formulation combines irreducibility of the support and the closed direct
image criterion with generic lissity, the smooth affine heart calculation
and the characterization of intermediate extension by boundary vanishing.
It makes no assertion about uniqueness of the open or simplicity for an
arbitrary shifted irreducible lisse sheaf.
