# The regular centralizer comparison on outer forms

This is the descent to a base scheme of the morphism in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, Lemma 2.1.1, p. 30. Work over a
field satisfying `GoodCharacteristic` for a split pinning. Take a scheme
over the field, an étale right torsor for a discrete group, a twist of
the base changed group by lifted automorphisms of the based root datum
and a toral twist for the same torsor. The Lie schemes are specified by
representations of the corresponding relative Lie functors. A
`KostantPair` gives the characteristic map and section in these models
with their split descriptions.

The group $I$ is the stabilizer of the adjoint action and $J$ its pullback
along the section. `TwistedCentralizerComparisonStatement` asserts that
there is a split homomorphism extending regular transport and a unique
homomorphism $\chi^*J\to I$ on the twist agreeing with it in every
frame. Agreement compares the ambient group elements on every framed
test scheme, for every Lie point and every group element fixing its
Kostant representative. The homomorphism on the twist is equivariant
for the action on the base and conjugation on the output.
