# Pinned coordinates on the integral ambient torus

`LiePinnedIntegral` gives the integral model data for the torus used in the ramified Lie factor calculation of Waldspurger §5.4. The ambient pinned torus splits over the inertia fixed field of the chosen Galois extension $L/F$. The integral model over the extended valuation ring contains a closed split torus. The comparison hypothesis identifies the generic image of every tuple of geometric units with the image of a pinned torus point having those values on a specified basis of characters. Existence of these model data is a hypothesis.

`DiagramPinned.action_of_fixed` concerns a splitting over any intermediate field $E$. An automorphism of $L$ fixing $E$ lifts to the geometric field. Every geometric cocharacter extends from $L$, and in turn from $E$. Compatibility of cocharacter extension with the inverse automorphisms and the identity on $E$ proves that the coweight component is trivial. Faithfulness of this component gives triviality on the root datum.

`split_L` extends the supplied splitting along the tower of fields. Applying the preceding argument to the inertia fixed field gives `unramified` on the ambient characters. Given the standard Levi torus data and agreement of the source pinned action with character transport, `roots` uses these ambient characters for the root inclusion. Then `pin_unramified` follows from `LiePinnedLevi.pin_eq_one`.

For `equivariant`, evaluation at the pinned point and the supplied tuple define homomorphisms on the character lattice with values in the geometric units. The basis comparison gives equality on the entire lattice by integral linearity. `DiagramPinned.torus_equivariant` applies because `twist_weights` identifies the character action with ordinary Galois transport.
