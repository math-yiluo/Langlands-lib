# Compatible orbital measures on the adelic groups of norm one

`SimilitudeAdelicOrbitalMeasures` assumes the two trace normalizations, finite matching data for a pair of tensor tests and real charts. It asks for orbital measures relative to Haar measure at every point of both norm-one groups, with the identity twist on the base and the generator on the restriction of scalars. Each centralizer has right invariant Haar measure and a compatible quotient measure.

For every ordinary rational trace representative, the measures must satisfy `SimilitudeMeasuredTransport` on its ordinary and twisted adelic fibres. In particular the centralizer isomorphisms respect the given conjugation formulas under scalar change and identify rational points for principal targets.

This is the measure existence part of the individual orbital comparison. The finite matching data supply right invariance locally, while the real charts give compact factors and abelian scalar factors. Together they motivate passing from the Haar choices in `SimilitudeMeasuredCentralizers` to quotient measures.
