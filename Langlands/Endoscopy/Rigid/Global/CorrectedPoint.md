# Removing the central correction on a reference torus

This is the pairing calculation in the proof of Proposition 4.4.1 of Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic representations* (2018). Let $S$ be the reference torus, $T=S_{\rm sc}$ its preimage, $t_v$ the point on the local plus torus of $S$ and $y_v$ a point of the local plus center for the simply connected group.

`torusPlusPull` precomposes characters with the map of plus lattices induced by a commuting square. `CoverDiagram.correctedPoint` forms
$$
u_v=\frac{\operatorname{pull}(t_v)}{y_v|_T}.
$$
Its geometric coordinates in `correctedPoint_coordinates` use the global map of quotient lattices by naturality of completion. The pullback identity for a global point $r$ says exactly that $u_v$ is the image of $r$.

For a rational reference lift, `ReferenceLift.pairingTerm` multiplies the correction pairing by the inverse pairing of the projected class with $t_v$. `pairingTerm_eq` uses conjugacy of the localized cocycles, compatibility of the reductive pairing with the covering torus and functoriality of the torus pairing. The result is the inverse pairing of the localized covering torus class with $u_v$. Consequently, equality of the geometric coordinates of $u_v$ suffices for local independence (`pairingTerm_congr`).

Suppose that the chosen decomposition groups cover the finite Galois quotients, the local extensions are canonical and the global torus family respects localization. If the $u_v$ have a common geometric character, `torusDiagonal_iff` supplies a single global plus point. Applying `reference_pairing_product` gives finite multiplicative support and product one for the pairing terms. These assertions concern the pairing contribution to the transfer factor.
