# Existence of a discrete lift in rank two

`Langlands.KazhdanPatterson.KPRankTwoGlobalLiftExistenceStatement` isolates the
existence assertion of `KPRankTwoGlobalCorrespondenceStatement`. It is a
proposition definition. Dropping the last conjunct of the witness condition
in that statement gives precisely this one.

Let $K$ be a number field containing the $n$-th roots of unity, with compact
adele quotient. Use the specified Kazhdan–Patterson cover of $\mathrm{GL}_2$
with twist zero. The hypotheses on the Steinberg projections, kernel maps,
integral splittings, Hilbert symbols, torus quotient and local topologies are
unchanged. Fix a faithful coefficient character $\varepsilon$, continuous
ring isomorphisms in both directions between the two models of each finite
completion fixing $K$, and a nonzero finite right invariant measure $\nu$
on the automorphic quotient.

Suppose a cuspidal realization $S$ is trivial on the split centre, is spherical
at infinity and is metic at each finite place. The conclusion asks for a
closed irreducible subspace $V$ of $L^2(\nu)$ genuine for $\varepsilon$.
For **every** finite place, a local component of $V$ must lift by the character
relation to a local component of $S$, using the specified identification of
completions. The subspace $V$ is chosen before the place. There is no
uniqueness assertion here.

The source of the image condition is the theorem and remark (i) in §5.3
of Y. Z. Flicker, *Automorphic forms on covering groups of GL(2)*, Invent.
Math. 57 (1980), 179–181. As in `KPRankTwoGlobalCorrespondenceStatement`,
sphericity restricts the infinite components and meticity expresses the
finite image condition for generic components. The conclusion uses
`IsKPFinitePlaceGlobalLift` at finite places only. It does not assert the
extra central character relation of Flicker's Definition 1 or cuspidality
of the subspace on the cover.
