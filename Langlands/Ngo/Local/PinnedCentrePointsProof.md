# Parametrizing points of the root kernel

`Langlands.Ngo.Local.pinnedCentrePoints` proves `PinnedCentrePointsStatement`:
the rational points of the scheme-theoretic centre of a split pinned group
are parametrized by the characters of $X/Q$, where $X$ is the character
lattice of the pinned torus and $Q$ the integral span of the roots.

`pinnedCentrePoints` uses `splitRootKernelCenter` on the affine test over
the ground field. Character evaluation in global units is bijective for a
split torus. Converting between global units and coefficient units through
the multiplicative group gives a torus point realizing any prescribed
homomorphism into the coefficient units. Both descriptions give the same
condition of being trivial on the roots.

For each character of $X/Q$, its pullback to $X$ kills the roots. The
resulting torus point therefore comes from a rational point of the
scheme-theoretic centre. Equality of two such points implies equality of
the corresponding torus points by the closed immersion of the torus.
Evaluating characters and using surjectivity of the quotient then gives
injectivity of the parametrization.

In the other direction, a central point lies in the root kernel. Its
character values define a linear map from $X$ into the units written
additively. The span of the roots is in its kernel, so the map descends by
`Submodule.liftQ`. The resulting parameter recovers the torus point because
characters separate points. The centre inclusion is monic, giving the
original central point as well.
