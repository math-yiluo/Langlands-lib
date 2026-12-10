# Cuspidal discrete-series coefficient equality

The declaration `Langlands.HarishChandraSchwartz.rationalCuspidalDiscreteCoefficient` assembles
Waldspurger VIII.4.2 on the actual rational points of a connected reductive group over a
nonarchimedean local field of either characteristic. For the structural choices of
`RationalCuspidalDiscreteCoefficientStatement.{u, uV}`, the raw image
`rationalCuspidalCentralImage` under the central integral `p_χ` equals the canonical algebraic
sum `discreteSeriesCentralCoefficientSpace` for the continuous unitary character `χ`. The
carrier universe `max u uV` accommodates representations realized on spaces of functions on
`G(F)`. The central subgroup is the point image `A_G(F)` of the given split component. The
integral uses the given Haar measure on `A_G(F)`, and square integrability uses the given
Haar measure on the Borel quotient `G(F) ⧸ A_G(F)`.

## Proof

`rationalCuspidalDiscreteCoefficient_of_joint` in `RationalCuspidalRankZero` assembles the
inclusions by antisymmetry. `BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence`
in `Langlands.BruhatTits.SpecialCompact.JointBasisProof` provides a special compact subgroup
with a simultaneous standard basis and finite Cartan covering.
`rationalSchwartzConstantTermConvergence` in `RationalSchwartzConstantTermConvergenceProof`
proves absolute convergence for Schwartz functions along every translate of the radical of a
proper standard parabolic.
`rationalCuspidalCentralProjectionFinite` in `RationalCuspidalCentralProjectionFiniteProof`
proves VIII.4.1. Its finite-dimensionality conjunct gives the dimension bound on the
projected cuspidal span at each compact open level.

- `DiscreteCoefficientCuspLift.rationalCuspidalDiscreteCoefficientLowerInclusion_of_joint`
  lifts every coefficient `f` of a canonical square-integrable representative to a
  cuspidal Schwartz function `m⁻¹ f c`. The cutoff `c` selects one `G¹`-coset in each of
  the finitely many cosets of `G¹ A_G(F)`, where `G¹` is the common norm kernel. The compact
  support of `c` on `G(F) ⧸ G¹` and coefficient decay give the Schwartz bound. Absolute
  convergence and vanishing of the coefficient's radical integrals give cuspidality,
  since `c` is constant along each translated radical. The representative's
  square-integrability predicate supplies admissibility for decay and radical vanishing.
  Central equivariance of `f` cancels the character weight in the integral. The remaining
  cutoff integral is the positive finite mass `m` of `A_G(F) ∩ G¹` for the given central Haar
  measure. `rationalSchwartzCentralConvergence` identifies the raw image with its linear
  span, so it contains the algebraic sum of the lifted coefficient spaces.
- `rationalCuspidalDiscreteCoefficientUpperInclusion_of_joint` uses the structural compact
  data and finite-dimensional projected levels. Central weights come from
  `rationalSplitCenterHeight`. The ambient Schwartz `L²` estimate is obtained from
  `rationalXiSquareIntegrable_of_upperBound rationalXiUpperBound`. The resulting upper
  inclusion in `RationalCuspidalDiscreteUpper` applies `SchwartzCentralDiscreteUpper` to the
  right-translation representation on projected functions from a fixed left level `H`.
  For each compact open `J`, the `J`-fixed space injects into the projected bi-invariant
  span at `H ∩ J`. VIII.4.1 makes this span finite dimensional, giving admissibility. The
  positive invariant form is the `L²` pairing for the given quotient Haar measure.
  Lemma I.6.1 expresses a coefficient of the admissible right orbit span of a vector as a
  finite linear combination of its two-sided translates. Translation stability puts those
  coefficients in the raw image, where the quotient norm estimate makes them square
  integrable. Unitary semisimplicity puts the coefficients in the canonical discrete-series
  sum. Smooth evaluation at the identity realizes the original projected function as one
  of these coefficients, and universe lifting gives the sum at `max u uV`.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques (d'après
Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333. The retained original has
literature ID `waldspurger-2003-plancherel` and SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`.

The statement corresponds to VIII.4.2, printed pp. 330–331. Waldspurger obtains the lower
inclusion from group-Levi wave packets and Fourier inversion on the finite central-character
fibre. The implemented cutoff uses the product property of III.7 (printed p. 273) and the
coefficient decay of Corollary III.1.2 (printed pp. 263–264). For the upper inclusion,
Waldspurger uses the convolution identity and a reproducing vector. The implemented proof
uses the coefficient closure of I.6.1 (printed p. 249) and smooth evaluation, with the
projected-level finiteness of VIII.4.1 (printed pp. 327–330).
[Waldspurger 2003](https://doi.org/10.1017/S1474748003000082)
