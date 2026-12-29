# Compact types after adelic extension

This is a derived step for the test spaces in Arthur, *A stable trace formula I*, §3, pp. 38–39, and the character comparison in §6, pp. 88–89, (6.6).

Fix a level $V$ containing every archimedean place and a family of `Factors` there. Assume that the component of each element of the chosen archimedean compact $K$ lies in the corresponding compact subgroup at each infinite place. Then `rotationAtLevel` maps $K$ into `Factors.subgroup`. Indeed the adelic insertion of an element of $K$ is norm one and trivial at every finite place. Restricting to $V$ and inserting identities elsewhere gives the original point.

Fix the outer tuple $j$. For the centrally projected two-sided convolution with arbitrary continuous compactly supported middle function $b$, `extended_bound` gives a common finite-dimensional space of functions on $K$ for both families of coefficients of its adelic extension on the norm-one group. The space is independent of $b$ and the point of evaluation.

The proof pulls the space in `Factors.projected_bound` back along `rotationAtLevel`. Multiplication by level points leaves the outside part unchanged on both sides, by the product decomposition. If the local coordinate is outside the local height domain then all translated coefficients vanish. Otherwise the outside unit contributes a scalar independent of the rotation, so the coefficients belong to the same pulled-back space.

For a smooth group of fixed relative dimension, `realize` applies `averaged_lift` to the resulting bounds. Given inversion invariance of the group measure, admissibility for the indicated restricted representations and a smooth compactly supported adelic lift for each extended projection, it constructs `Factors.Realization`. Compact finiteness of the original lifts is unnecessary. The existence of these smooth lifts is a separate requirement.
