# Preservation of discrete support under relative Jacquet restriction and induction

`twistedLeviDiscreteSupportPreservation` proves
`TwistedLeviDiscreteSupportPreservationStatement` for a characteristic-zero
cyclic extension with its supplied module topology. For the supplied Haar
measures and test-function transfers, precomposition by \(L \circ CT\)
preserves the span of irreducible twisted characters with discrete support.
The base field, extension field and complex carrier universes are independent.

The proof presents the extension field as a finite extension of \(\mathbf Q_p\)
with the same topology. It checks preservation on the generators of the span
using the comap under the transpose of \(L \circ CT\). Jacquet transfer
identifies the first composition with the trace of the actual relative Jacquet
pair and supplies its admissibility and finite length. Induction transfer
identifies the second composition with the trace of its relative smooth
induction. This induction is admissible and has finite length.

Twisted dévissage reduces the resulting trace to the stable irreducible
subquotients of the induction. Second countability gives an equivalent
representative of each of these subquotients in the original carrier universe,
and equivariance transports its twisted trace. A generator of discrete support
shares a cuspidal induction with a discrete representation. If the generator
is itself discrete, a relative cuspidal embedding supplies the induction.
The constituent support comparison puts each subquotient in this same
cuspidal induction, so its trace belongs to the discrete-support span.

This implements the support-preservation step in Rogawski (1988), proof of
Proposition 11.2, printed p. 229.
