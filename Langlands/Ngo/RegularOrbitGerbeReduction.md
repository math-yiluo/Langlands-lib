# Applying the orbit calculation to the regular Lie scheme

`regularOrbitGerbe_of_inputs` proves `RegularOrbitGerbeStatement` from
`RegularOrbitStatement`, `LieRegularStatement` and the existence of
twists in `FppfTorsor.TwistedTorsorStatement`. This is the fibrewise
part of the argument in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §2.2, Proposition 2.2.1.

Use invariance of the regular open to restrict the adjoint action.
The smooth surjective orbit of the Kostant section supplies both
the orbit cover and, by evaluation at the identity, a lift of the
section to the open. The inclusion of the open intertwines the two
actions by `onInvariantOpen_act_comp`. The pinning supplies smoothness
of the group and the Lie scheme is separated over the field. Apply
`sectionOrbitGerbe_of_twist` with these data, invariance of the
characteristic map, and the section identity.

`regularOrbitGerbe` obtains the full statement by applying `regularOrbitGerbe_of_inputs`
with `regularOrbit`, `lieRegularStatement`, `FppfTorsor.twistedTorsorStatement`.
