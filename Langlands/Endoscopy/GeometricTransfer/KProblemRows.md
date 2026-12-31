# Common Levi rows in a single K-space component

This is the component calculation for the real K-space comparison of transfer with Levi restriction in Mœglin–Waldspurger, volume 1, I.2.3, I.3.1 and I.4.11. All measures are held fixed.

`RealStable.smooth` and `KOrbital.Component.smooth` use the given manifold charts. Local compactness of the rational groups implies finite dimensionality of the models. For an auxiliary group the construction takes its affine structure morphism as an instance. The factor and measure hypotheses `Laws` turn the chosen component rows into a smooth `Problem`.

`contribution_eq` computes the contribution on any transversal of a norm row. The archimedean matching theorem identifies the two full-centralizer sums, and positivity of the auxiliary discriminant allows cancellation of its square root. The scalar `twistDet` is retained. Independently of the factor law, `contribution_zero` proves that a row with empty rational norm locus contributes zero, since its finite transversal must be empty.

A `Component.Term.Comparison` supplies compatible restriction charts, identifying the source chart with that of the given component test integral and the auxiliary chart with the prescribed common chart. It includes algebraic norm alignment with the source embedding of that integral. Under the parabolic orbit identity, `Comparison.contribution` lifts the lower transversal to the upper row. The comparison of matching sums and equality of the moving torus determinants then give equality of the two contributions. No existence of matching functions is required for this row calculation.
