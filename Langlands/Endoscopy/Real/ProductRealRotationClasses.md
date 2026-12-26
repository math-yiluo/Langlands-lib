# Real endpoints of Galois transporters for elliptic rotations

Let $R$ be the rotation in a fixed real plane chart of signs $z$, viewed over $\mathbb C$ using the complex chart $E$. There are two descriptions of the real classes in its geometric orbit.

* [The Galois datum](ProductRealRotationDatum.md) takes the fixed points of the complex orbit modulo conjugation by the fixed subgroup.
* [The real orbit](ProductRealFullOrbit.md) takes real isometries that become specially conjugate to $R$ over $\mathbb C$, modulo real special orthogonal conjugation.

For strongly regular coordinates `realClassesEquiv` identifies these quotients. `realClassesEquiv_class` specifies the map on representatives. If the endpoint $x^{-1}Rx$ of a right transporter $x$ extends $\delta$, the rational class of $x$ maps to the class of $\delta$. In particular, `rationalClass_eq_iff` tests equality of the rational classes of two transporters by real special orthogonal conjugacy of their real endpoints.

## Proof

`endpoint_intertwines` exhibits $x^{-1}$ as a conjugator from $R$ to the endpoint. Conversely a special conjugator $g$ to a complex extension of a real point gives the transporter $g^{-1}$ by the fixed point criterion. These two facts use no regularity.

Under strong regularity, `transporterCycle` reads the centralizer cocycle of $x$ in the equivariant torus chart. At complex conjugation $\sigma$, its value represents $x\sigma(x)^{-1}$. The boundary comparison makes it the ordinary cocycle of the conjugator $x^{-1}$. For a marking of $\delta$ by signs $r$, [the class calculation](ProductRealRotationPairing.md) gives $[r/z]$. Transferring back to Galois cohomology gives `invariant_eq` and hence [the kernel parametrization](ProductRealRotationKernel.md) sends the rational class to $r$. Existence of a marking yields the converse `rationalSigns_eq_iff`.

The sign map of the real quotient has the same value on this representative. To check it, transport the charted class map along the equality of the charted and geometric orbits and use uniqueness of the signs of a marking. The complex chart over the reference real chart is unique. Composing one sign map with the inverse of the other therefore gives the claimed equivalence on endpoints.
