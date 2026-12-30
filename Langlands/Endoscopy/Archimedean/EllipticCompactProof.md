# Compact detection of elliptic inducing parameters

`ellipticCompact` proves `EllipticCompactStatement`. For a fixed continuous matrix representation $\tau$ of $K$, the proof gives a finite set of elliptic section indices that works simultaneously for all inducing parabolics with the required Levi and all complex exponents.

This is a step toward the forward support bound in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.3.4 (1), printed p. 461 (`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`). The source bounds the spectral types in the Paley–Wiener image for a finite set of compact types. The theorem here bounds indices detected in the ambient normalized inductions. Passing to the Paley–Wiener image and assigning spectral types are separate steps.

## Restriction to the zero Levi

Take the parabolic pair witnessing ellipticity. Its full Levi representation restricts irreducibly to the zero Levi $M$. Indeed, each Levi element factors as an element of $M$ times a split exponential. The split exponentials act by scalars, so every closed $M$-invariant subspace is invariant under the full Levi. Transport the Haar measure on the norm-one subgroup of the full Levi to the norm-one subgroup of $M$ by `leviZeroSliceEquiv`. The theorem `isDiscreteSeries_restrictToZeroLevi` transports square integrability, and irreducibility and unitarity give admissibility.

Applying `NormalizerSplit.maps_split` to the identity automorphisms in both directions shows that equal full Levi subgroups have equal split parts. The zero Levi, its compact inclusion and the restricted action depend only on the split part once the full Levi is identified. Unpacking the parabolic pairs and substituting the split parts makes these identifications definitional. Thus the restriction remains a discrete series for every parabolic in the assertion.

## Removing the exponent and the choice of parabolic

For any complex exponent, apply `compactFrobenius` to a nonzero compact intertwiner into the induction. By `compactFrobenius_injective` the resulting $K\cap M$-intertwiner into the restricted discrete series is nonzero. The predicate `supported` records the Levi equality, the discrete series condition and this restricted detection. It contains no exponent. By `supported_congr` it is unchanged by a change of parabolic with fixed split part.

Fix a parabolic. If there are no supported indices the bound is immediate. Otherwise inner type descends through the full and zero Levis. Applying `discreteSeriesExistence` to a supported restriction gives cuspidality and hence a compact Cartan in $M$. The theorem `fullDiscreteTypes` now supplies a finite set of unitary equivalence class representatives for the restricted discrete series detected by $\tau|_{K\cap M}$. For each representative, `normalizerSplit` bounds the indices having that restriction up to unitary equivalence. Their finite union covers the supported indices for this parabolic.

Finally every index has a semistandard Levi by ellipticity. If $P_0$ is minimal, `semistandardSplits` gives finitely many possible split parts. Choose one parabolic per split part and take the union of the finite sets just obtained. If $P_0$ is not minimal, `NormalizerLift.IsElliptic` precludes any index.
