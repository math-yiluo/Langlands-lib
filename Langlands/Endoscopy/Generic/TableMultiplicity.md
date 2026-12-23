# Individual Whittaker multiplicity in a classical table packet

`TableMultiplicityStatement` specializes the principal comparison for
AGIKMS, Corollary D.1.3. It concerns an entry of a `PacketTable` which
presents a tempered parameter, with ECR1 at that entry. Fix a connected
`ClassicalPacket`, a Whittaker datum and a `TableChart` at the datum.
Require a bijection from the full packet occurrences at this datum to
the table occurrences preserving the representation labels. No packet
size restriction is imposed.

On the principal side take a general linear group over the given
`PadicField` with twist `glTwist`. Identify it with the table group by
a topological group isomorphism respecting twist and Haar measure. Use
an irreducible admissible complex representation, an equivalence with
the transported table representation, and a nonzero standard Whittaker
functional fixed by the transported extension. The twisted character
must have the local expansion `TwistedGerm` for each extension
intertwined with the table extension. Require the indicated square
homogeneities, compact type approximation and stability, eventual twist
invariance, isolation at the chosen index with positive scale \(d\), and
independence of the Fourier transforms of the regular distributions.

On the connected side take a `GermModel` for the characters of the
actual packet. Assume its orbit fiber and orbital measure data and a
scaled chart using the same contracting sequence as the twisted chart.
In the full even orthogonal row assume compatibility with the outer
automorphism of the table chart. Require `AdjointTests` and `Transfers`
for the projected matching relation, with the same scale \(d\).

For every regular index with `WhittakerLattices` for the fixed datum,
`AtOrbit` holds. In particular any nonzero Whittaker functional spans
its space on that member. The regular coefficients are indicators of
having nonzero Whittaker space, and exactly one connected member has
such a space. Determining its component character additionally requires
the endoscopic argument.
