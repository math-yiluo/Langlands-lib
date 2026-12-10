# Cartan subalgebras and character differentials on the identity component

`lieEquivToIdentityComponent` uses `identityComponent_lieAlgebra` to identify
the Lie algebras of a linear real reductive group and its identity component
inside the ambient algebra. `identityComponentCartanSubalgebra` and
`identityComponentCartanEquiv` give the corresponding subalgebra and the
restricted equivalence. The equivalence preserves nilpotence and the
normalizer condition, so it takes Cartan subalgebras to Cartan subalgebras.
Since the involution on the ambient algebra is the same, it also takes
compact Cartan subalgebras to compact Cartan subalgebras.

`identityComponentCompactCartanInclusion` includes the compact Cartan
subgroup of the identity component into the compact Cartan subgroup of the
original group. The adjoint actions are conjugation by the same element of
the ambient algebra. The two exponential maps also have the same image in
the ambient algebra on corresponding Lie algebra elements.

`isAnalyticallyIntegral_identityComponentCartanSubalgebra` restricts the
continuous character that witnesses integrality. Exponential compatibility
identifies its differential with the original form composed with the inverse
Cartan equivalence.
