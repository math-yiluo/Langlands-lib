# The regular quotient on a pinned outer twist

`TwistedRegularGerbeStatement` gives the neutralization of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §2.2, Proposition 2.2.1, p. 31,
with the regular characteristic map of §1.2, Lemma 1.2.3, p. 10. It treats
the outer form with its twisted Kostant section before twisting by dilation.

Let a toral twist and a pinned group twist over a scheme over a field in
`GoodCharacteristic` be equipped with a `ToralTwist.KostantPair`. On the
regular locus `K.regular` the characteristic map is smooth. This locus is
invariant under the relative adjoint action and contains the section.
For any test scheme with a parameter in the twisted characteristic base,
`NeutralOverParameter` gives the description of the corresponding regular
quotient groupoid by torsors under the section stabilizer at that parameter.
The additional `SectionGerbeCoherence` supplies fully faithful functors with
the prescribed essential image, natural frame maps and comparison
isomorphisms for arbitrary changes of parameter, satisfying the identity
and composition laws.
