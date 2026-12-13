# Sphericity of isotypic components outside a finite set

`KPDiscreteSphericalComponentStatement` uses the number field, positive
rank and degree, integral levels, splittings, Steinberg and Hilbert symbol
data, twist, local topologies and finite right invariant quotient measure
of [finite component existence](KPDiscreteFiniteComponentStatement.md).
Let $X$ be **any** nonzero complex subspace of the quotient $L^2$.

Outside a finite set of finite places, $v$ is tame. Transport the subgroup
`A.liftedLevel (.inl v)` of the adelic factor to the twisted local model
by `WeilHilbertSymbol.kpFinitePlaceCoverEquiv` followed by the inverse of
`kpFinitePlaceTwistedCoverEquiv`. For every choice of local splitting data
making this equivalence a homeomorphism the transported subgroup is compact
and open. For **every** smooth complex representation of the twisted local
model for which $X$ is isotypic along `kpFinitePlaceTwistedAdelicEmbedding`,
the fixed space under this subgroup is nonzero. The finite exceptional set
can depend on $X$ and works simultaneously for the stated choices.

This internal statement isolates the sphericity needed to apply spherical
tests to the prescribed outside components in
[rank-two discrete trace comparison](KPRankTwoDiscreteTraceComparisonStatement.md).
Its origin is the continuity of the right action together with the
restricted product topology and the density clause of
`IsKPL2RightTranslationIsotypic`. It assumes no irreducibility or
genuineness and makes no existence or dimension assertion beyond the
nonvanishing of fixed vectors for supplied components.
