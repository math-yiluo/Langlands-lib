# A maximal torus containing the full twisted centralizer

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.1.3, p. 5, define strong regularity using a preserved geometric
Borel pair, an abelian centralizer and a torus as its identity component.
The following consequence gives the factorization used in the
[cohomology of rational classes](RowKernel.md).

Let $G$ be connected reductive over a field $F$, let the twisting
automorphism have finite geometric outer order, and let $m$ be a
`RegularModel` of a rational twisted point. Write $Z$ for the full smooth
affine centralizer represented in this model. An `EnclosingTorus`
consists of a maximal $F$-torus $t:T\to G$ and a morphism $j:Z\to T$
whose composite with $t$ is the given inclusion. `exists_enclosingTorus`
proves existence, and `throughTorus` drops maximality to obtain the
factorization required by `classSubgroup`.

## Proof

The fixed subgroup is closed by the equalizer description. Composing
with the closed immersion of $Z^\circ$ gives a closed torus in $G$,
which extends over $F$ to a maximal torus $T$. The main point of
`range_le_maximal` is that **every** such $T$ contains $Z$.

Pass to an algebraic closure. A positive power of the adjoint action is
inner, by multiplying the inner twists in the iterate and commuting
iteration with base change. For the preserved Borel pair $(P,T')$ use
[the fixed regular cocharacter](InvariantBorel.md) $\lambda$ with
centralizer $T'$. The full geometric fixed group is commutative and
contains $\lambda$, so it lies in $T'$. Since $\mathbb G_m$ is connected,
$\lambda$ factors through the identity component of the geometric fixed
group. The base change isomorphism of identity components therefore puts
$\lambda$ in the base change of $T$ as well. That torus centralizes
$\lambda$, hence it lies in $T'$. It stays maximal by the
self-centralizing property of maximal tori of connected reductive groups.
Thus the factor into $T'$ is an isomorphism.

These inclusions hold on all test schemes. Faithfully flat quasi-compact
descent of range containment along the field extension gives the inclusion
of $Z$ in $T$ over $F$, and the representing monomorphisms give $j$.
