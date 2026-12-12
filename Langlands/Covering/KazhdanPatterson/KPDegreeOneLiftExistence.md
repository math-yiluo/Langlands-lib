# The prescribed unitary character lift in covering degree one

`KPDegreeOneLiftExistenceStatement` gives the degree-one case of
`KPSquareIntegrableLiftExistenceStatement` for every positive rank over a
nonarchimedean local field of characteristic zero. It allows arbitrary cocycle
and pairing with values in $\mu_1(F)$, a trivial group.

For any integer determinant twist and local splitting data, fix a faithful
coefficient character and a genuine cover central character whose values on
scalar power lifts agree with a given unitary linear central character. For each
irreducible essentially square-integrable linear representation with this scalar
action, there is a genuine irreducible smooth representation of the cover with
the specified central character. It is essentially square-integrable modulo the
centre for every Haar measure on the central quotient and satisfies the
pointwise relation `IsKPCharacterLift`.

## Proof of `kpDegreeOneLiftExistence`

This is an application of group transport and the ordinary character theorem in
the Library. In degree one `orderOneCoverEquiv` identifies the cover with the
linear group by projection. Pull back the given representation along this
continuous group isomorphism. Admissibility and irreducibility are preserved,
and genuineness is automatic. The linear representation is square-integrable
by `squareIntegrable_of_unitary_scalarCharacter`. Push each quotient Haar
measure forward by `centralQuotientCongr` and use
`isSquareIntegrableModCenter_comp_continuousMulEquiv` to obtain square-integrability
on the cover. The trivial twist witnesses essential square-integrability.

Every central element projects to a scalar matrix. Injectivity of projection
makes it the scalar power lift of that scalar, so compatibility identifies its
action with the prescribed cover character.

At a regular semisimple $x$, obtain a linear character value by
`BaseChange.ordinaryRegularSemisimpleCharacterValues_charZero`. Its pullback
is the value at $x^*$ by `JacquetLanglands.HasCharacterValue.comp_equiv` and
`projection_kpTwistedStarMap`. The power fibre consists only of $x$ and the star
ratio is trivial. The lift constant equals one since the centre degree and the
covering degree both equal one. This proves the character identity.
