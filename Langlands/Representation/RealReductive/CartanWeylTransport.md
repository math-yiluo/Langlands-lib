# Weyl orbits and wall shifts under change of Cartan

Knapp, *Representation Theory of Semisimple Groups* (1986), Theorem 12.26 and proof, pp. 460–462, uses translation to a wall of the Weyl chamber. The following change of coordinates lets the finite weight calculations for translation be used on another Cartan subalgebra.

For `A : CartanModuleTransport d H K`, `A.formEquiv` transports linear forms from $H$ to $K$ by precomposition with the inverse of the restricted Lie equivalence. The intertwining map on the representation takes each weight vector to a vector with the corresponding transported weight (`weight`).

`A.weylEquiv` conjugates the action on the Cartan dual by `A.formEquiv`. To show that the result belongs to the second root reflection group, transport the two opposite root vectors and their bracket. Evaluation on the bracket is preserved, so the normalized reflection formula holds on the new dual. Subgroup closure induction gives the result for all products and inverses. Applying the construction to the inverse transport gives the inverse equivalence.

The equivariance identity restricts the equivalence to the two stabilizers, giving `card_stabilizer`. It carries injectivity of the orbit map to the new Cartan (`injective_orbit`). In `uniqueWallShift`, pull each Weyl element back across the equivalence. The original matching index still works by linearity. Pulling back a second Weyl element witnessing an orbit coincidence gives uniqueness of the same index.

For split Cartans in a finite-dimensional algebra, `parameterCharacter` expresses the two parameter characters as Verma scalars using weight bases and real regular elements on each side. The shifted Verma transport identity applies because the enveloping center is fixed pointwise.
