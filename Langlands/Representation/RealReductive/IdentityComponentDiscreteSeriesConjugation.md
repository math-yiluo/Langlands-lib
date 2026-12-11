# Discrete-series representations under ambient conjugation

Suppose the norm-one slice of \(G^0\) is all of \(G^0\). For \(a \in G\),
pulling a Hilbert action back along \(g \mapsto a^{-1}ga\) on \(G^0\)
preserves irreducibility. The function `identityComponentConjRegularCharacter`
composes a function on the norm-one slice with inverse conjugation. With
trivial split Lie component, the resulting function is a regular character
for the pulled-back action and the Haar measure pushed forward by
\(g \mapsto aga^{-1}\).

The exponential identity shows that composition by forward conjugation
preserves smooth test functions. Their compact support is transported
by the homeomorphism. The change of variables identifies the integrated
operator for the pulled-back representation with the operator for the
composed test function on the original representation. It gives the
same trace and transports the integrability of the regular character
against test functions.

For \(a\) in the ambient maximal compact subgroup, conjugation preserves
the maximal compact subgroup of \(G^0\). The compact orbits of each
vector before and after the pullback have the same span, so the
\(K\)-finite vectors agree. Changing variables in their matrix
coefficients proves square integrability for the pushed Haar measure.
Together with parameter transport and the Cartan formula in
`IdentityComponentCharacterConjugation`, this gives a discrete series
of the conjugate regular parameter.
