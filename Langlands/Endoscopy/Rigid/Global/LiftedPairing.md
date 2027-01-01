# The correction on a local covering torus

Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic representations*, proof of Proposition 4.4.1, passes from a pairing on the centralizer to a pairing on its simply connected preimage. This module separates the local calculation from the global origin of the centralizer class.

For a coherent family $C$ and a maximal torus, `TorusLiftAt C s v` consists of a rigid class on the preimage torus whose image on the simply connected group is the localization of the rigidifying class of $C$. The torus class may be chosen separately at each place. `ReferenceLift.torusLiftAt` provides one by localization at a rational reference, using conjugacy of the rigid cocycles on the cover.

`project` pushes the class to the original torus. `original` uses this projection and the given refined point. `adjusted` uses the covering class and the pullback of the refined point divided by the restriction of the central correction. For any quasi-split evaluation $\alpha$, `adjusted_term` identifies the latter term with the former term multiplied by the correction. The proof substitutes the specified image on the cover, applies `corrected_pairing` to the completed maps and cancels the restricted central character.

For a matched torus, `liftedInput` uses the local factors of the common lift. `liftedInput_congr` proves equality of these inputs for arbitrary choices of the two local adjustments with the covering class fixed. Indeed the corrected characters have the same global lattice coordinates by `correctedPoint_eq`, and the coordinate map is injective. `liftedInput_term` gives the correction formula with these characters. For a localized reference lift, `liftedInput_reference` recovers `correctedReferenceValue`.
