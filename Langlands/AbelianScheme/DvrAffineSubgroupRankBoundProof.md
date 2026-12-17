# Bounding the dimension of an affine generic subgroup

`Langlands.AbelianScheme.dvrAffineSubgroupRankBound` proves
`DvrAffineSubgroupRankBoundStatement`. Let $G$ be a separated group of finite
type over a discrete valuation ring and $H$ an affine closed subgroup of its
generic fibre. Suppose that after a field extension $H$ is smooth of dimension
$d$. For any geometric fibre and any homomorphism $q$ from that fibre of $G$
to an abelian variety with smooth kernel of dimension $t$, the conclusion is
$d\leq t$.

Take the schematic closure $C$ of $H$ in $G$ using `GenericSubgroupClosure`.
It is flat and of finite type, has generic fibre isomorphic to $H$, and is
separated because it is closed in $G$. Its generic fibre is affine, so
`GroupScheme.dvrGenericAffineness` gives affineness of $C$ over the base.

On the specified geometric fibre, consider the neutral component of the
reduced subgroup of $C$. It is smooth, connected and affine. Its composite
with $q$ is trivial by `eq_one_of_smooth_connected_affine_of_proper`.
The kernel point equivalence factors the closed immersion through the kernel
of $q$, and the factor is again a closed immersion. Hence this component
has topological dimension at most $t$. Its underlying space embeds as an
open subset of the fibre of $C$, since reduction preserves the topology and
the neutral component is open. This gives a point where the relative local
dimension of the fibre is at most $t$.

Relative local dimension is invariant under base change. Thus the open locus
in $C$ of relative local dimension at most $t$ is nonempty. The generic
subgroup has dense image in its schematic closure, so this locus meets it.
The proof transports the dimension at such a point through the generic-fibre
isomorphism and a further field extension. On the resulting smooth scheme
over a field each point has local dimension $d$, giving the inequality.
