# Unitarizable smooth factors at finite places

`SmoothFactorsStatement` is a local analytic step in realizing the
restricted products in Arthur, §1.5, Theorem 1.5.2 and (1.5.3)–(1.5.5),
and Mok, §2.5, Theorem 2.5.2 and (2.5.1)–(2.5.8). It relates a smooth
character, as used for example in `Classification.LocalGroup.theta`,
to the Hilbert operator traces in `OccurrenceModel.SliceIdentity`.

Let $G$ be a second countable, locally compact, Hausdorff, totally
disconnected topological group with the Borel measurable structure. Take
an admissible smooth complex representation on a nonzero vector space
and assume it admits an invariant positive definite Hermitian form.
For any chosen open subgroup $K$, the statement asks for a `LocalAction`
and a dense injective equivariant linear map $j$ into its Hilbert space.
For **every** open subgroup, the Hilbert fixed space is exactly the image
under $j$ of the smooth fixed space and is finite-dimensional. If the
smooth $K$-fixed space has dimension one, the distinguished unit vector
of the action spans the Hilbert $K$-fixed space.

For every Haar measure and locally constant compactly supported complex
test, $j$ intertwines the algebraic and Hilbert integrals. The Hilbert
operator is trace class and its trace agrees with `Character.distribution`
for that same measure. The statement requires unitarizability of the
particular representation being used. It does not give the unitarity
or sphericality of a packet member from its parameter.
