# Framing a Picard family on each test

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§4.5.6–4.5.7,
pp. 62–63, presents the Picard stack using frames at a mark. The proof
of Proposition 4.15.1, p. 85, uses a quotient of local and global factors.
The following comparison lets an unframed family supply the global factor
in [the construction of representatives](ResidualRepresentatives.md).

Fix a parameter over $\operatorname{Spec}\Omega$, a smooth commutative
coefficient group $J$, a mark and a `RigidifiedRepresentation` $E$.
For a family $A$ in `parameterStack` on $U$, `orbitFamily` takes the
frame torsor with its map to the represented group. `orbitFamily_eq`
identifies this object with the value of `toFrameQuotientStack`.

Given a map $j:V\to U$ and a section of the frame torsor above $j$,
`framePresentation` constructs a point $z$ of the represented group on
$V$ and two isomorphisms. The restriction of the quotient family is the
orbit object of $z$, and the underlying Picard object at $z$ is isomorphic
to the restriction of $A$. The proof converts the section into a lift
through the chart using the equivalence of iterated slices. The lift
contains the second isomorphism. Its first projection agrees with the
value of the equivariant map by `frameRep_point`, so `pullIsoOfPoint`
gives the first isomorphism.

If $\Omega$ is algebraically closed and $V=\operatorname{Spec}\Omega$,
`framePresentationAt` obtains the section by `geometric_section`. It
applies reindexing along the inverse of `parameterTestId` to the second
isomorphism, identifying `unframedPoint` at $z$ with `parameterValue` of
$A$ at $j$ on the original curve family. This uses no section over $U$.
