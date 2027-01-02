# The chamber of the connected centralizer

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. II, VII.5.2, p. 814, one fixes a pinning of the connected centralizer with Borel given by intersection with the ambient Borel. The modified Galois action preserves this pinning and agrees on its torus with the twisted torus action. `DescentChamberStatement` states a conditional step in that construction on geometric points.

Fix an ordinary parameter $p$, a geometric representative $q$ of its first coordinate, a split pinning $P$ of a model $H$ over the algebraic closure and an identification $e$ of its points with the connected centralizer. `DescentSemilinear.Algebraic` requires the identification to come from a closed embedding. `DescentPinned.Torus` identifies the pinned torus on points with the intersection with the ambient torus.

For each root $a$, `points P a` is the group of field points of the intrinsic root subgroup. We take the positive sign for roots occurring in the chosen Borel. `Compatible` requires that $a$ be positive exactly when some nonidentity element of this root group maps into the ambient Borel. This expresses the chamber condition using the usual root subgroup description of a Borel containing the torus. It is an explicit hypothesis on the pinning.

The statement uses `DescentBasedStatement`, `DescentSimpleStatement`, `DescentExtensionStatement`, `DescentPinnedStatement`, `DescentMarksStatement` and `DescentSemilinearStatement`. It gives three conclusions.

* For each based lift, `Preserves` gives a root datum automorphism preserving positivity and the simple roots in both directions, and sending points of each root group into the indicated root group under the prescribed geometric transport. This follows by changing scalars and applying the torus-compatible isomorphism. Borel preservation detects positivity, and the simple roots are the indecomposable positive roots.
* The lift permutes the torus orbits of the marked simple points, since these orbits are the punctured simple root groups. The marks are evaluations at one of the parametrizations with pinned differential.
* `DescentPinned.Actions` gives locally constant lifts after normalization, an action on the labels, and actions on the connected centralizer and its enlargement $I_q$, with locally constant orbit maps. It specifies agreement on the torus intersections and comparison with every lift permuting the marks exactly.

The construction requires neither a rational representative nor a nonempty set of simple roots. It does not identify the roots with the ambient active pairs or construct a descended group over the ground field.
