# Extending natural maps on affine tests

The lemma `extend_tests` gives the gluing step for passing from a classification
on affine tests to a morphism on a general parameter scheme. It is an elementary
consequence of Zariski gluing of scheme morphisms. Neither the base $B$ nor the
schemes $T,G$ over $B$ require affineness or separation assumptions.

Suppose that every $B$-map $p:U\to T$ from an affine scheme determines a
$B$-map $c_U(p):U\to G$, naturally under precomposition by maps of affine
$B$-schemes. For any two such maps $p:U\to T$ and $q:V\to T$, consider their
fibre product over $T$. On each member of an affine cover of that fibre product,
the two composites to $T$ coincide. Naturality thus gives equality of the two
maps to $G$ on the cover and hence on the fibre product.

Apply this compatibility to pairs of charts of an affine cover of $T$. The
prescribed morphisms glue to a morphism $f:T\to G$ whose compatibility with
the structure maps holds on the cover. Given any affine test $p:U\to T$, pull
back the cover along $p$. The same fibre product compatibility for $p$ and
each chart inclusion proves $f\circ p=c_U(p)$ on this cover of $U$. Finally,
the chart inclusions themselves are affine tests and determine $f$ uniquely.
