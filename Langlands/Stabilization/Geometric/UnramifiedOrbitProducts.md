# Products of ordinary orbits with an unrestricted finite factor

In the enlargement of the place set in J. Arthur, *A stable trace
formula I. General expansions*, §2, pp. 30–32, one forms products of
classes on the original set with bounded classes at the new places.
For the geometry of the ordinary orbits the second class can be
arbitrary. This extension and the proofs below are internal.

Write \(V\subseteq S\) and \(W=S\setminus V\).
`GlobalCentralTorus.fullOrbit` uses the central torus and all
conjugators. `classProduct` pulls a pair of sets back under the two
restriction maps. `fullOrbit_product` identifies the orbit of a tuple
with the product of the two orbits of its restrictions. Restricting
the central factor and the conjugator gives one inclusion. In the
other direction both component tuples agree on both sets of places.
After identifying the tuples we choose a central element and a
conjugator in each coordinate and assemble the witnesses.
`classProduct_inj` recovers both nonempty factors from their product
using surjectivity of joint restriction.

When \(V\) contains all infinite places, `fullOrbit_eq` uses central
height correction to replace an arbitrary conjugator on \(V\) or \(S\)
by one in the corresponding height domain. `orbit_product` therefore
decomposes the orbit with height-domain conjugators at \(S\) using
height-domain conjugators at \(V\) and all conjugators at \(W\).
This identity of sets does not require that the representative
restrict to a point of the height domain at \(V\).

`prod_restrict` splits a finite product by extending the factors by one
off \(S\). `Character.onPlaces_restrict` and `height_restrict` apply it
to the local characters and to the local heights of one fixed global
component, respectively. Heights are written multiplicatively.
