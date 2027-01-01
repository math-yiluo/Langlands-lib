# Comparing disc models along two paths to a base

Let $b:Y\to S$, $f:Z\to Y$, $c:U\to S$, $d:V\to Z$, and $r:V\to U$
be morphisms of schemes with $cr=bfd$. Suppose $H$ is a group scheme on $S$,
$J$ one on $Z$, and $e:f^*b^*H\simeq J$. The intended application takes
$U,V$ to be two coordinate discs. The construction works for any such diagram.

`CurveFrame.discModel` is the isomorphism
$$r^*c^*H\simeq d^*J$$
obtained by passing through the pullback along the common composite and
applying $d^*e$. For a test $W$ over $V$, `readDisc` uses its inverse and
the base change adjunction to view a point of $d^*J$ as a point of $c^*H$
on $W$ over $U$. The projection of this point into $H$ is the composite
through $J$, $e^{-1}$ and the two projections to $H$. This is `readDisc_fst`,
proved by the projection formulas for `Descent.pullbackComparison` and the
pullback of a morphism.

Given a second triple $H',J',e'$, let $j:c^*H\to c^*H'$ and $v:d^*J\to d^*J'$
be disc group homomorphisms. Assume the two model isomorphisms intertwine
$r^*j$ with $v$. Then `readDisc_map` intertwines postcomposition by $v$ with
postcomposition by $j$. The proof moves the inverses across the given square
and applies naturality of the base change adjunction.

Two formulas relate this construction to loops. For an arc $d$ over a
commutative coefficient ring and a group scheme $J$ on its target,
`DiscProduct.punctureLoop_fst` recovers the original puncture section upon
projecting its loop in $d^*J$ to $J$. This follows by cancelling the extra
pullback on the coefficient ring itself. For any Springer centralizer family
and any coefficient algebra, `DiscProduct.referenceLoop_eq_comp` identifies
its reference loop map with postcomposition by its disc homomorphism. In both
proofs `Loop.sectionsEquiv` computes the underlying morphism by projection from
a pullback.
