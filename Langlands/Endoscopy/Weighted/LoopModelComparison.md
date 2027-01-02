# Group and field comparisons on the same disc square

Let $k$ be a field, $U$ a group over $k[[t]]$, $F$ a valued field,
$M$ an integral model over $\mathcal O_F$ of a group $G/F$, and $p$ a
group isomorphism from $G(F)$ to the loop group of $U$ evaluated at $k$.
`LoopModelComparison` consists of a `DiscSquare` comparing $k[[t]]\to k((t))$
with $\mathcal O_F\to F$ and a map of underlying schemes $U\to M$ above the
disc isomorphism. The map must take $p(g)$ to `groupPoint` of $g$ along the
puncture isomorphism for every $g$. `punct` identifies the puncture used by
the loop functor with the ring test for $F$ over the target disc. It uses
`selfTest_comp` and commutativity of the square.

For affine $G$, a Springer datum $D$ on $U$, and $x\in\operatorname{Lie} G(F)$,
`Fields` asks for a universally closed map from the scheme of fields of $D$
to the Lie vector scheme of $M$ over the same disc isomorphism. The map must
intertwine the given action with the adjoint action on all test schemes and
take the reference field on the puncture to `liePoint` of $x$. `springer`
combines these data into a `SpringerLieComparison` by checking the point and
reference identities on underlying scheme maps.

`ofLaurent` constructs the group comparison when $F$ is a valued extension
of $K((t))$ with an expansion into $\Omega((t))$ over $K((t))$ identifying
the fields and their valuation rings, for an extension $\Omega/K$. Use a
square $d$ identifying the $k$ and $\Omega$ discs with their punctures.
Here the model and group over $F$ come by extension from $K((t))$. Assume
a flat disc group $H$ over $K[[t]]$ with the given generic identification
and a map to the original model compatible on the generic fibre. A projection
from $U$ to $H$ over the projection through $d$ must send $p(g)$ to the
expanded `branchPoints` of $g$ along the puncture of $d$.
Then `laurentModel` on the composite square gives the required map. Its
point identity follows from `laurentModel_point` after viewing the loop as
a ring point via the identity base map at the self test.
