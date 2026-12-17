# The sheaf of matching pairs

Write $u,d,k$ for the structure maps of $U,D,K$ over $S$, and
$i\colon K\to U$, $j\colon K\to D$ for maps over $S$. For
[`Comparison`](../BundlePatch.md) data $X=(A,B,\alpha)$, the arrow
$\alpha\colon i^*A\to j^*B$ can be arbitrary. The construction here
only uses the identities $ui=k=dj$.

## Direct images

`edge i A` maps $u_*A$ to $k_*i^*A$ by the unit for $i$, composition
of direct images and transport along $ui=k$. On an open $V$ of $S$,
this is section pullback from $u^{-1}V$ to $k^{-1}V$ along $i$.
`compareEdge` follows this map by $k_*\alpha$. Form the pullback

$$
G(X)=u_*A\times_{k_*j^*B}d_*B
$$

using `compareEdge` and `edge j B`. This is `glue X`. Evaluation on
$V$ followed by passage to sets preserves this pullback, as in
`Modules.OpenCoverModuleGluingProof`. Thus `pairs` shows that `fst`
and `snd` identify its sections with precisely the pairs agreeing
in $\Gamma(k^{-1}V,j^*B)$. If $u,d,k$ are affine and $A,B$ are
quasicoherent, `glue_qc` uses closure under inverse image, affine
direct image and pullbacks of sheaves of modules to give
quasicoherence of $G(X)$.

## Maps into the pullback

For a sheaf $M$ on $S$ consider maps $a\colon u^*M\to A$ and
$b\colon d^*M\to B$. `compatible_iff` says that their comma
compatibility on $K$ is equivalent to equality of the two maps
from $M$ to $k_*j^*B$ through the adjoints of $a,b$. Indeed, the
canonical overlap isomorphism matches the two iterated pullbacks of
each section of $M$ by the square formula for `sectionPullbackLE`.
Naturality of section pullback then gives the two composites on
these sections. This test detects equality of the maps on $K$ by
applying the adjunctions for $i$ and $u$ successively (`edge_ext`).

Consequently the adjoints of the two projections give a morphism
`comparison X` from the restrictions of $G(X)$ to $X$. Conversely
any compatible pair from the restrictions of $M$ induces a map
`lift` from $M$ to $G(X)$. The projections recover its two adjoints,
so `lift` is injective on morphisms. Lifting the identity defines
`unit`. Naturality of the adjunction in the source and equality on
both projections give `lift_map`, which identifies the lift of the
restrictions of $f\colon M\to N$ with $f$ followed by the unit at $N$.
