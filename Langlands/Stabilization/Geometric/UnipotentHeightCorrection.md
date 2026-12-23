# Correcting conjugators with the positive split component

This internal construction concerns the height restriction in the orbital
classes for Arthur, *A stable trace formula I*, §§1–2. It proves
`GlobalCentralTorus.heightCorrection` for every finite set $V$ containing
the infinite places. The central factor may be chosen in the full centre
of the component even when the prescribed torus $Z$ is trivial.

Fix a global component $M$. Choose a maximal split component of its centre
by `exists_isSplitComponent`. Restriction of rational characters is injective
by `centralSplitTorusCharacter` and has finite index by
`characterRestrictionFiniteIndexStatement`. Thus the logarithm of the
positive torus maps onto the real character dual of $M$. For a prescribed
height take the image of the inverse under
`PositiveRealTorus.positiveAmbientLogEquiv`. The section formula gives its
height, centrality holds at each place, and
`PositiveRealTorus.atFinitePlace_intrinsic` gives the identity at every
finite place.

`ComponentLocalization.placeEquiv` exhibits the conversion from the local
component to the coefficient model as a multiplicative equivalence. It
uses the localization isomorphism, the base change equivalence on points,
and the comparison of the two models of the completion.
`GlobalKGroup.restrictComponent` uses its inverse to restrict the adelic
point to $V$. For any adele trivial outside $V$, its logarithm is the sum
of the logarithms of the individual insertions, expressed multiplicatively
in Lean. The proof removes one place at a time by multiplying by the
inverse of its insertion. At the empty set, extensionality on local points
gives the identity. Consequently restriction preserves the chosen height.

`GlobalKGroup.exists_central_height` gives the resulting central tuple.
Lift the component labels of a conjugator to a global index and use the
negative of its height. Multiplication by the tuple leaves conjugation
unchanged and gives zero height, hence membership in the required domain.
`DistributionBasis.finite_elliptic_of_representatives` applies the orbit
argument from `UnipotentOrbitalFiniteness`. Its remaining inputs are
`UnipotentOrbitStatement` and finite lists covering the local unipotent
conjugacy classes.
