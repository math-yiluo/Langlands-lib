# Transporting the gauge and the lifted coroots

In the splitting invariant of Langlands and Shelstad, *On the definition
of transfer factors* (1987), §§2.3 and 3.2, the product is indexed by roots
of the pinned torus in the simply connected cover. The $a$-data and
$\chi$-data are indexed by characters of the ambient torus $T$. `Transport`
records the comparison needed to use the same root set in both products.

Given a conjugating isomorphism to $(T_{\mathrm{sc}})_K$ from the splitting
cocycle, `exists_transport` chooses a root datum for that maximal torus.
The two comparisons `ConjugatingIsoRootsStatement` and `ScRootPullbackStatement`
give a bijection from the pinned roots to the ambient roots. Pullback along
$T_{\mathrm{sc}}\to T$ gives the transported characters, and cocharacter
pushforward sends the transported coroots to the ambient coroots.

The bijection respects negation by injectivity of the transported root map.
The pinned positive roots thus define a gauge. Extend the lifted coroots
$y_x$ by zero off the root set. On roots, injectivity of `Choice.corootMap`
reduces their oddness and Galois equivariance to the corresponding facts
for ambient coroots. The criterion for membership in $R_H$ transfers by
the same pushforward identity. Independently, `open_kernel` uses a finite
splitting extension for the character action to give an open subgroup of
its kernel, which ensures local constancy of the change cocycle.
