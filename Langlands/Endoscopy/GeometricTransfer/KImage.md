# The image of simultaneous transfer for a real K-diagram

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.4.11(ii), p. 96, uses the invariant quotient of the entire real K-space. It gives both the simultaneous image and the image of the cuspidal subspace. `KDiagram.image_of_descent` derives these conclusions for a supplied real diagram from the elliptic and filtration hypotheses below.

## Measure lines and extensions

The source is $I(K\tilde G(\mathbb R),\omega)\otimes\operatorname{Mes}(G(\mathbb R))$, with the common Haar line of the components. `MeasuredElliptic` is the finite product of the stable test quotients tensored with their respective Haar lines. `MeasuredExtended` includes the extra coordinates indexed by Levi pairs. The equivalences `ellipticCoord` and `extendedCoord` apply the Haar coordinates of the stable spaces component by component.

`Extends x y` means that $x$ agrees with $y$ on the top indices and satisfies the simultaneous equations in these frames. These require invariance under pair automorphisms, equality of the relevant restrictions with the prescribed pair coordinates, and vanishing of the irrelevant restrictions. `extends_iff` uses injectivity of the elliptic coordinate equivalence to read the top equalities as one projection identity. Under `Covered`, every extended coordinate is a top coordinate or occurs as a relevant restriction. Thus `projectionInjective` makes the extension unique, and `projected_iff` recovers this extension by inverting `extendedCoord` on a witness for the projected image.

`measuredCuspidal` is the common kernel of the source constant terms in the source Haar frame. `measuredCuspidalTarget` requires each measured elliptic entry to be fixed by the corresponding automorphisms and to vanish under every proper restriction, both relevant and irrelevant. The two membership lemmas give these characterizations directly.

## Conditional image theorem

The rows in `rows` use `KOrbital.matching` on all components with a common real stable target for each elliptic datum. `image_of_descent` assumes continuous maps realizing those rows, elliptic coordinates with the forward row identity, and `Descent` for the torus system and local patches, including stable smoothness and source realization and detection. It also assumes coverage, comparison with the extended map, the source grading, the target leading-term condition, and detection and lifting on the proper layers.

`RealCusp.Coordinates.image` gives injectivity of projection and the diagram image theorem in fixed frames. `measured_coord` intertwines the transfer maps before and after choosing frames. `measuredImage_of_image` transports injectivity and the two range calculations through these equivalences. In particular `MeasuredImage` says that transfer is injective, its image consists exactly of families with a unique extension, and its cuspidal image equals `measuredCuspidalTarget`. Constructing the descent and graded comparison data for a given K-space is outside this argument.
