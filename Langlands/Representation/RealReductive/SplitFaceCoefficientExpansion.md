# Face expansion on a split translate

Fix a standard face of a minimal pair, a pair of compact factors and an
offset $T$ in the minimal split part. Assume all complementary simple roots
are nonnegative on $T$. For the smooth centre-finite, compact-bifinite
functions of `exists_splitFaceCoefficientExpansion`, a chamber expansion
with finite leading exponents gives a normalized face expansion at this
offset. The degree bound is unchanged. Its exponents belong to the image of
the chamber exponents under restriction. The series converges absolutely to
the function sufficiently far from the face walls.

Write $T$ as the sum of an included face vector $U$ and the complementary
offset. If $J$ denotes the joint logarithmic coordinates, the argument
of the joint series is $J(H+U)$. `translatedLogarithmicExpansion` substitutes
these affine linear polynomials for the coordinate variables in each joint
polynomial and multiplies by $\exp(\mu(U)-\rho(U))$. Bounding the degree of
each substituted monomial proves the degree assertion. Evaluation gives
exactly the joint term at the translated argument, with the joint frequency
corresponding to $\mu$ under `affineLogarithmicWeightEquiv`.

The joint series at the fixed complementary parameters comes from
`exists_coefficientFaceLogarithmicExpansion`. A common nonnegative upper
bound for the finitely many translated active thresholds suffices to apply
its convergence assertion. Reindexing by the frequency equivalence transfers
both summability of the norms and the value. The weight restriction identity
transfers support containment. If all complementary simple roots are strictly
positive on $T$, the same identity identifies each joint fiber with the
restriction fiber, giving its exact sum for every $H$.

This change of variables derives the split-translate form of the face
expansion in Casselman and Miličić (1982), §6, from the joint series.
