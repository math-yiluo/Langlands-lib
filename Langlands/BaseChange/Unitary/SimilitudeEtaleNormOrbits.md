# Regular general linear norm orbits over the coefficient algebra

The general linear group over the coefficient algebra is a product of general
linear groups over fields. If a cyclic norm is conjugate to the scalar
extension of a regular semisimple element, its projection to every field is
regular semisimple. Its ordinary conjugacy orbit is therefore the product of
closed field orbits. By the cyclic norm lemma, the twisted orbit is exactly
the inverse image of that product under the continuous cyclic norm map. This
gives the closed embedding of the twisted orbit quotient.

For a specified norm conjugator \(z\),
`UnramifiedEtaleCoordinates.normAssociatedCentralizerEquiv` first uses
the exact-norm centralizer isomorphism at \(z^{-1}\delta\sigma(z)\) and
then transports it back by conjugation by \(z\). Its value on a centralizer
element \(t\) is \(z\,t_L\,z^{-1}\), where \(t_L\) is the scalar extension of
\(t\). General linear concordance at the exact norm gives matching through
this isomorphism, with integrability supplied by the closed ordinary and
twisted orbit embeddings.
