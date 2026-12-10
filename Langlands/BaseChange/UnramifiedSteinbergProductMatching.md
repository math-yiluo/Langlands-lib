# Matching normalized products of unramified Steinberg factors

Let \(F\) be a finite extension of \(\mathbb Q_p\). The smooth complex
representation `unramifiedSteinbergProduct F B z` of \(\mathrm{GL}_n(F)\)
is normalized parabolic induction from the ordered block shape \(B\).
Its block \(i\) is the centered Steinberg representation twisted by the
unramified determinant character with uniformizer value \(z_i\).

For positive \(n\) and unitary parameters, `unramifiedSteinbergProduct_iso_iff`
identifies isomorphism of two products with equality of their multisets of
block ranks and parameters. Each factor is irreducible and square-integrable
modulo the full center by the centered Steinberg properties and invariance
under unitary twists. Square-integrable unitarity supplies the invariant
positive form required by `temperedBlockUniqueness`. That theorem matches
the blocks by actual isomorphisms after rank transport. The parameter
uniqueness theorem identifies their uniformizer values. Conversely, equal
parameter values at equal ranks give identical factors after transport.

The isomorphism `unramifiedSteinbergProductTwistIso` moves a determinant
twist of parameter \(\zeta\) inside normalized induction. Successive twists
then multiply each parameter by \(\zeta\).
The theorem `unramifiedSteinbergProductMatching` applies the matching
criterion with \(|\zeta|=1\). The product is isomorphic to its twist exactly
when a rank-preserving permutation sends each parameter \(z_i\) to
\(\zeta z_i\).
