# Bounded global parts and the zero rational sum

Arthur, *A stable trace formula I. General expansions*, §2 and §7,
pp. 93–94, constructs the extended elliptic sets inductively. The
following strengthening of the global part condition in
`EllipticRationality` is useful for the central case of (2.8) in
*A stable trace formula II. Global descent formulas*, §2, pp. 25–28.

`BoundedGlobalPart` requires a global point bounded outside \(S\).
Either its localization belongs to the locus of the part, or a point
of the quasi-split inner form matches a tuple in that locus. The
second alternative uses compact containment in the local groups of
the quasi-split component. Forgetting the bounds gives `GlobalPart`.

For ordinary elliptic labels the required point is part of the
definition. For the extended sets `boundedParts` assumes that each
auxiliary image of a stable label preserves bounded global parts.
It follows the two alternatives defining the extended endoscopic
set. The inverse matrix preserves the part of an ordinary elliptic
label. An auxiliary label is handled by induction in the smaller
setting, using closure of the solution and then the image hypothesis.
The forward transfer matrix preserves the part in the passage back
to ordinary labels.

`RealizesCentralParts` is a separate arithmetic hypothesis. For a
bounded global part and a semisimple class in it with central quotient
image, it asks for a rational central lift bounded outside \(S\).
It is stated independently of the choices of bases and levels.
`MeasuredSystem.central_zero` uses both hypotheses. A nonzero
endoscopic coefficient would give an extended elliptic label by
the coefficient recursion. Its bounded part and central image give
a central lift, whose rational weight is nonzero by `CentralOrigin`.
Thus the coefficient vanishes when all weights are zero, including
the case of an empty rational fibre. The two arithmetic hypotheses
are left open.
