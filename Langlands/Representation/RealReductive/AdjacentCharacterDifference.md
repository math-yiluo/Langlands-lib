# Subtracting the two adjacent limit characters

For a connected group, `HasTwoCartanVanishing` collects the hypotheses of
the vanishing argument on two specified Cartans. It requires polynomially
bounded simple Cartan expansions at a fixed infinitesimal character, Weyl
wall matching, conjugation invariance on the regular set and vanishing at
all regular points centralizing either Cartan.

Consider adjacent positive systems $S\cup\{\beta\}$ and
$S\cup\{-\beta\}$ on the compact inverse Cayley Cartan. Assume that the
compact coroot generator for $\beta$ is the inverse Cayley normal.
For two limits with the same parameter $\lambda$, dominance on both
sides forces the pairing with $\beta$ to be zero. Since $\lambda$ is
purely imaginary, the coroot evaluation formula gives
`normal_zero_of_adjacent_limits`.

`hasTwoCartanVanishing_of_adjacent` concerns connected real points,
nondegenerate parameters and unitary limits. It takes the wall Levi
series with finite extension quotient and basic irreducible discrete
series data, regular character functions for its zero-exponent induction
and the two limits, and the local identities `HasAdjacentWallValues`.
For the induced character minus the two limit characters, pulled back to
the full group, the two Cartans are the compact inverse Cayley Cartan
and the original Cartan of the real root.

* `CayleyWallInducedExpansions` and `LimitSimpleCartanExpansion` give the
  same infinitesimal character by independence of the positive system.
  Nondegeneracy gives irreducibility of the limits.
* The induced character is a finite sum of tempered characters. This and
  the unitary irreducible limits give Weyl wall matching by
  `TemperedSumWallMatching`. Both the expansion and matching conditions
  are closed under subtraction.
* Regular character invariance gives invariance of the difference. The
  compact cancellation is part of the local identities. `CayleyWallDensity`
  extends the split comparison from the positive tubes to all regular
  points of the original Cartan.

`HasTwoCartanVanishing.eq_zero_of_one_pair` gives a conditional global
conclusion when coroot values are real with at most one singular pair.
It requires that every single inverse Cayley test in `ZeroSplitRateTests`
with compact target and vanishing normal in this infinitesimal character
fiber have source conjugate to the second Cartan. Invariance transports
vanishing to those sources, so `eq_zero_of_one_pair_of_weylMatching`
applies. The conjugacy hypothesis is separate from the character bounds.
