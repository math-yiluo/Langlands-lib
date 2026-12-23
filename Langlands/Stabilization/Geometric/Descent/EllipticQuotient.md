# Ellipticity and the invariant weight under a central quotient

The rational indicator in Arthur, *A stable trace formula II. Global
descent formulas*, §1, pp. 11–13, combines ellipticity with an outside
level condition. This module compares the ellipticity tests on both sides
of a quotient $q:G\to Q$ by an induced central torus $Z$.

For $j:H\to Q$, `CentralCocharactersIn j` means that every central
$F$-cocharacter of $H$ maps to a central cocharacter of $Q$. Taking $j$
to be the inclusion of the neutral centralizer gives `IsElliptic`.
The property is invariant under a change of source by an isomorphism.

For a connected affine source locally of finite type, a cocharacter is
central if and only if its composite with the quotient is central
(`central_iff`). One direction is descent through a flat surjection.
For the other, the preimage of the central cocharacter's range is central
by `MultiplicativeTypePreimageCentral.Hyp.isCentral`. Both $Z$ and
$\mathbf G_m$ are of multiplicative type, and connectedness of the source
gives geometric connectedness. The original cocharacter factors through
this preimage by the pullback property.

Suppose now that $F$ has characteristic zero, $j$ is a closed inclusion
and $P=G\times_Q H$ is connected. Then `centralCocharactersIn_preimage_iff`
identifies the tests for $P\to G$ and $H\to Q$. The projection $P\to H$
is again a quotient with kernel $Z$. Thus we may test centrality both
in $P$ and in $G$ after projection. For the direction from $P$ to $H$,
take a central cocharacter of $H$ and lift its image in $Q$ to $G$
after a nonzero power, using `exists_cocharacter_lift`. This gives a
central cocharacter of $P$ by the pullback property and the test for
$P\to H$. By hypothesis it maps centrally to $G$. Project to $Q$ and
remove the power using `central_of_power`. The other direction projects
a central cocharacter of $P$ to $H$ and reflects centrality from $Q$ to $G$.

For $x\in G(F)$ take $H$ to be the neutral centralizer of $q(x)$.
`isElliptic_iff_of_range` assumes that the subgroup represented by $P$
is the neutral centralizer of $x$. The resulting isomorphism supplies
connectedness of $P$ and identifies the tests. `isElliptic_iff` obtains
this equality from the first clause of `RationalComponentRatioStatement`.
It requires no semisimplicity hypothesis on $x$.

Over a number field, `invariantWeight_eq_of_bounded` combines the result
with `invariantWeight_eq` for a lift bounded outside $S$, assuming $S$
contains the infinite places, the levels are hyperspecial outside $S$,
and the quotient point belongs to the image levels almost everywhere.
