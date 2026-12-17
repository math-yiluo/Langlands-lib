# Relative torsor points over the original base

This module supplies the point calculations for `FppfTorsor` excision.
For $U$ over $S$ and a torsor $P$ for $G_U$, `total P` denotes its total space
viewed over $S$, with `π P` the map to $U$. A point on $T$ over $a:T\to U$
is written as a map $p:T\to\mathrm{total}(P)$ satisfying $p\gg\pi_P=a$.
This lets the gluing argument compare points with different base maps in the
same hom set.

`liftPoint` and `down` pass between this description and morphisms over $U$.
`liftGroup` identifies $G(T)$ with the group of points of $G_U$ on $T$ viewed
over $U$ via $a$. `act` transports the torsor action along these identifications.
`act_left` computes its underlying scheme map when the two inputs come from
points over $U$ by precomposition. This gives naturality (`act_comp`), and
the group comparison gives the unit and multiplication laws. `transitive`
transfers the unique translating element for two points with equal base maps
from `FppfTorsor.simplyTransitive`.

`push` forgets the base of a torsor morphism and `proj` is the first projection
from a reindexed torsor. The pullback universal property gives `proj_lift` and
`proj_ext`. Both `push` and `proj` commute with the transported action.
For `act_proj`, `proj_smul` combines the action formulas for change of group
and pullback. `group_proj` identifies the projection of the acting element
through the comparison between the iterated and the direct base change.
