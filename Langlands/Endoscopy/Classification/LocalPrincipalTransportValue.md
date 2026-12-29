# Transfer of the value of a saturated orbital integral

`PrincipalCuts.Descent.Transports.value_eq` compares the two normalized
orbital integrals in `Descent.Transports`. It allows separate twists on the
two groups and uses the specified measures on the full twisted centralizers.

## A test constant on its nonzero set

Let \(S\) be the nonzero set of the test \(f\), let \(c\) be its constant
value there, and let \(J\) be the compact open level that preserves \(S\)
under twisted conjugation. Write \(X\) for the set of cosets \(qJ\) with
\(q^{-1}x\theta(q)\in S\). The centralizer of \(x\) acts on \(X\) from the
left. Its orbit mass sum adds the reciprocals of stabilizer volumes over
the orbits, using the given centralizer Haar measure.

The weight in `Orbit.value` is trivial. Evaluating the quotient integrand
on representatives therefore gives the twisted orbital integral of
\(c\,1_S\). The formulas `twistedOrbitalIntegral_saturated` and
`measure_saturatedPiece_eq` of `SaturatedOrbitMass` express the normalized
value as
\[
  D_x\,c\,\operatorname{vol}_G(J)\,
       \operatorname{toReal}(\operatorname{orbitMassSum}(X)).
\]
Here \(D_x\) is the discriminant multiplier stored in the orbit. The proof
uses the compatibility of the quotient measure and the two Haar measures.
The centralizer is closed, hence locally compact, and inherits second
countability. These facts supply regularity for the measure formula.

## Comparing the masses

Write \(i\) for the Levi embedding and \(t\) for the conjugator in
`Transports`. The chart identity `conj_i`, the equality of the two chart
embeddings and centrality of \(z\) give
\[
 x^{t i(m)}=i(z\,y^m).
\]
Thus \(mU\mapsto t i(m)J\) carries the contributing Levi cosets to the
contributing ambient cosets. The preimage of \(J\) is \(U\), which proves
well-definedness and injectivity. For surjectivity, factor a contributing
conjugator as \(t i(m)k\) with \(k\in J\). Conjugating by \(k^{-1}\)
preserves the nonzero set, so \(mU\) contributes.

The centralizer isomorphism \(e\) satisfies \(e(a)t=t i(a)\). The bijection
is therefore equivariant. Measure preservation under \(e\) and
`orbitMassSum_congr` identify the two sums. The final scalar identity in
`Transports` identifies the remaining products of discriminant, test value
and level volume. Multiplying gives the desired equality.
