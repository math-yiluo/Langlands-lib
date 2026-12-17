# Torsor reductions from orbit projections

For a homomorphism $i:H\to G$ and a left $G$-torsor $P$ over a scheme $S$,
`FppfTorsor.OrbitProjection i P q` requires an fppf surjection $q:P\to Z$
over $S$ whose fibres on all relative tests are precisely the $H$-orbits.
This is the fibre criterion for a quotient applied to the restricted action
on $P$. It is used with the left action convention of `TorsorExtension`.

`section_of_along` takes an equivariant map from an $H$-torsor to $P$ along
$i$. Its composite with $q$ is constant on every orbit, so it descends to
a section by the effective epimorphism property of the torsor projection.

Conversely, when the underlying map of $i$ in the slice category is a
monomorphism, `reduction` realizes the fibre over a section as an
$H$-torsor. The pullback is fppf and surjective over $S$. On every test
its inclusion into $P$ is injective with image the inverse image of the
specified section. The restricted action on $P$ preserves this fibre.
The identity and multiplication laws follow after composition with the
inclusion. The orbit criterion gives transitivity and freeness follows
from that of the original $G$-action and the monomorphism. This proves
the shear is invertible and supplies the required torsor with its map
along $i$.

`pull` transfers the criterion by the pullback adjunction, using compatibility
of the point equivalence with the action. `change` transports the group and
subgroup by compatible isomorphisms. `compare` identifies any two reductions
that give the same section. Each maps equivariantly to the constructed fibre,
hence isomorphically by `EquivariantMap.toHom`. The resulting comparison
preserves any two marked points with the same image in $P$.
