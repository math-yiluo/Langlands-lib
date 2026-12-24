# Cuspidality of factors away from the distinguished place

Arthur, *A stable trace formula III*, pp. 39–41, uses ordinary constant
terms and their stable transfers in every factor except the distinguished
one in (3.11)–(3.12′). To use two cuspidal places after this operation,
we need the ordinary factors to preserve cuspidality. This module gives
an internal criterion and a nonarchimedean construction using the orbital
quotients and normalized constant terms of `SimultaneousTransfer`.

`CuspidalRestriction C A P` is a linear map to the quotient `A.Q` carrying
$C$ into $P$. `lift` takes a representative under the quotient map and
preserves values at an arbitrary family of linear forms on that quotient.
This includes singular arguments whenever they act on this quotient.

For the nonarchimedean constructions the field has characteristic zero.
The source and stable spaces, parabolic charts, measure compatibility and
convergence are those of `SourceSpace`, `SourceLevi`, `LocalFamily` and
their constituents. `DescentLaws` is an explicit input. In particular
`constant` uses the normalized quotient map `SourceLevi.constant`. Its
regular evaluation is given by `SourceLevi.eval`. The identification with
the parabolic integral on tests is `SourceLevi.onTests`. For each proper
Levi in the diagram on $M$, `constant` uses `SourceLevi.constant_nested` to
identify iterated descent with direct descent, assuming the corresponding
inclusions and origins agree. Direct descent must vanish on $C$.
`CuspidalFamily.direct_zero` proves this if each direct descent factors
through one of the constant terms excluded by local $M$-cuspidality.

`stable` uses `RowLaws`, compatibility of the local family and existence of
matches for its top coordinates. For a relevant occurrence, a change of
identification is a linear equivalence. After this change
`LocalMatching.relevant` compares the matching rows with the corresponding
constant term. `zero_of_restricts` expands the matching sum at each point
of a separating set. Each source evaluation occurring in it factors
through the zero constant term, so the restricted transfer is zero.
For an irrelevant occurrence `LocalMatching.irrelevant` gives empty rows,
and `rowRestriction` gives zero. Together these are the two conditions in
`Diagram.stableCuspidal`. This argument needs no surjectivity of the
simultaneous transfer. For a coordinate labelled by a proper Levi,
`lower` uses existence of lower matches. It composes that transfer with a
proper constant term, so the entire resulting class vanishes on $C$.

These conclusions concern the supplied local diagrams. They do not
identify a particular global endoscopic localization with a coordinate,
construct its measures, or address archimedean transfer.
