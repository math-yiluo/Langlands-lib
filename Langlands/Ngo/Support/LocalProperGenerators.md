# Local equivariant generators for a proper family

`LocalProperGeneratorsStatement` works over an algebraically closed field
of positive characteristic different from ℓ. The family $X\to S$ is proper
and the parameter $P\to S$ smooth of relative dimension $d$. The projection
and the action give two product presentations over $S$. At a rational
point, assume that a map from an abelian variety $G$ of dimension $e$ to
the parameter fibre induces the specified action on the proper fibre $M$.
The condition on all test schemes expresses this restriction. Require an
ample line bundle on $M$, finite stabilizers at all rational points, and
nonvanishing of the top Chern power of every ample line bundle on $G$
with a suitable twist trivialization.

Factor the point through a strictly henselian local scheme with Noetherian
underlying space. Supply the two identifications of fibre functors. The map
to $S$ must be open immersive or satisfy the stated perverse heart and
simple boundary preservation conditions. Give a geometric endomorphism
on the pullback of the relative compact image and any family of endomorphisms
of that image that commute with it after pullback to $P$.

The degree-one homology of $G$ has rank $2e$. The total stalk of the
relative compact image at the specified point is finite dimensional and free
over its exterior algebra. For this same action the statement gives a product
retract (`IsCapProduct`) and local degree $-1$ representatives commuting with
the specified endomorphisms (`HasEquivariantCaps`). No equivariance of a
perverse decomposition is assumed.

The origin is Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§7.4.2, p. 117, Proposition 7.5.1, p. 122, the restriction in Corollary
7.5.4, p. 124, and §7.6, pp. 125–126. One can compute the fibre trace
by base change and restriction, apply freeness on the entire fibre, and
transport the local generators through the two fibre identifications.
The statement leaves the restriction map, local base and ample nonvanishing
as hypotheses.
