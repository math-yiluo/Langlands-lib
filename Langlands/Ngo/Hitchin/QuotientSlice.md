# Restriction to a transverse family

Ngô's proof of Proposition 4.15.1 in *Le lemme fondamental pour les
algèbres de Lie*, pp. 85–86, takes the quotient by the remaining groups
after dividing by lattices. The following sufficient criterion for a
Deligne–Mumford quotient is derived from the point fibres of a torsor
quotient. It allows an auxiliary smooth group of changes of frame in the
presentation.

Let $G$ be a flat group scheme locally of finite presentation acting on
$Z$ over $S$. For any $i:U\to Z$ over $S$, `sliceOrbit` sends $(u,g)$
to $g\cdot i(u)$. The isomorphism `sliceFiberIso` represents the point
fibre of the chart restricted to $U$, tested against the full chart $Z$,
by this map $U\times_S G\to Z$.

Indeed, over $b:V\to Z$, a point of the restricted fibre gives a map
$u:V\to U$. Composing it with $i$ and using the comparison isomorphism
for iterated pullback gives a point of the original chart fibre. By
`chartLabel` this point is equivalent to an element $g$ satisfying
$g\cdot i(u)=b$. Keeping $u$ recovers the entire restricted point since
one can cancel the comparison isomorphism. Conversely the label $g$
determines a chart point whose projection must be $i(u)$, by cancellation
of the action of $g$. This projection lifts via $u$, giving the required
restricted point. These operations respect restriction by naturality of
the label and of the comparison. No monomorphism hypothesis on $i$ enters.

Assume further that $G$ is smooth and affine over $S$, and $Z$ is separated
over $S$. The original chart gives a smooth surjective presentation because
its fibres are torsors (`chart_smoothSurjective`). The quotient has affine
diagonal, so all point fibres are representable by schemes. If `sliceOrbit`
is étale and surjective, descent of those properties along the smooth
presentation gives the étale surjective presentation `slice_etale` and
hence `deligneMumford_of_slice`. The criterion leaves existence of the
transverse family as a separate geometric question.
