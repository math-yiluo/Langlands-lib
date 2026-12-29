# Full Levi models in prescribed root coordinates

The root datum used to label parameters can be isomorphic to the one
obtained from a geometric pinning. This occurs for the subsystem cut
out by a point of the dual torus in ordinary endoscopy. The full Levi
allows one to use such an isomorphism \(L\) directly, since the set of
roots of the Levi is the whole root system.

`FullLevi.transportAction` conjugates the action \(\rho\) on the labelling
datum by \(L\). The group laws follow by cancellation on the weight
lattice and faithfulness of `RootPairing.Equiv.weightHom`.
`transportAction_weight` states that \(L\) intertwines the actions.

`coordinateLevi` is the full Levi construction of `FullLevi.localLevi`
with the coordinate isomorphism allowed to start at the labelling
datum. It uses the identity map on the group and the same pinning
over the separable closure on both sides of this identity.
`CoordinateModel` packages these choices with their integrality, a
geometric conjugator of the two maximal tori and an equality identifying
the pullback of the new weights with the prescribed weights transported
to the separable closure. Its `levi` is the resulting local Levi datum.

`CoordinateModel.nonempty` works in characteristic zero for a quasi-split
group with rational chamber, a reductive integral model, a finite
unramified quotient and an identification of the separable closure
with the field of the pinning. Assume the action of the quotient on
weights agrees through \(L\) with the Galois action of the pinning.
Faithfulness gives `GaloisRealizes` for the conjugated action, so
`FullLevi.exists_localLevi` supplies the integral pinning and its
coordinates \(E\). Replacing \(E\) by \(E\circ L\) preserves the torus
and both primitivity conditions. The intertwining identity proves
`RationalKostant.Compatible` in the new coordinates. Converting the
conjugating section to a geometric point and applying
`weight_trans_chartPullback` at \(L(\chi)\) gives the two comparison
identities of the model.
