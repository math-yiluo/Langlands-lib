# Joint continuation of the cuspidal-pair Eisenstein series from the general statements

`cuspidalPairEisensteinJointContinuationFromGeneral` proves
`CuspidalPairEisensteinJointContinuationFromGeneralStatements`. The three premises are
`EisensteinMeromorphicContinuationStatement.{0}`,
`EisensteinJointRootHyperplaneStatement.{0}` and `EisensteinImaginaryAxisHolomorphyStatement`.
The conclusion is `CuspidalPairEisensteinJointContinuationStatement.{0}` for the actual
cuspidal-pair sections and their unconditional Eisenstein sums. It gives one continuation
that agrees with the series on a right half-plane, admits jointly continuous local
pole clearing and is holomorphic on `Re s = 0`.

## Proof

The proof applies `cuspidalPairEisensteinJointContinuationReduction` with the three
premises and `cuspidalPairSquareIntegrableTwist`. The reduction transports the section
and the unconditional sum to the upper two-block parabolic of the group scheme `GL_N`.
It restricts the general continuation to the complex line on which the height twist is
`δ_P^(s/N)`. The twist theorem supplies square-integrable inducing data by removing
the unitary exponents of the block central characters. Imaginary-axis holomorphy for
those data returns to the original section by imaginary parameter translation.
See [the line reduction](CuspidalPairEisensteinLineContinuation.md),
[the joint reduction](CuspidalPairEisensteinJointContinuationReduction.md) and
[the square-integrable twist proof](CuspidalPairSquareIntegrableTwistProof.md).

## Number-field universe and applications

The proof reaches the target at universe `0`. Both `IsSquareIntegrableInducedForm` and
`RestrictionSplitCentre.canonicalMeasure` are defined for `F : Type` because the Weil
restriction to `ℚ` is taken inside one universe. This restriction enters in the
imaginary-axis argument through the normalized inducing data and the holomorphy
statement for those data. The comparison, line regularity and line reduction work for
`F : Type u`.

Applying `cuspidalPairEisensteinHolomorphyReduction.{0}` gives
`CuspidalPairEisensteinHolomorphyStatement.{0}` from these same premises. In general,
`cuspidalPairEisensteinHolomorphyReduction.{u}` needs joint continuation for `F : Type u`
to give coefficient holomorphy for `F : Type u`.

`cuspidalPairBoundaryNonvanishingEnlarged_of_eisenstein` uses coefficient holomorphy
and `CuspidalPairEisensteinCoefficientStatement` at the same field universe.
`cuspidalPairEisensteinDerivation` applies `cuspidalPairBoundaryNonvanishingReduction`
to the enlarged result to obtain standard boundary nonvanishing at the same universes.
`cuspidalPartialPairOrderOne_of_pairPole` and `cuspidalIsobaricPoleOrderReduction`
each take `CuspidalPairBoundaryNonvanishingStatement.{u, uQ}` for `F : Type u`.
`cyclicCuspidalFiberReduction` takes this premise at `.{uF, max uS uT}` for
`F : Type uF`.

## Sources

- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*,
  J. Amer. Math. Soc. 37 (2024), Theorem 2.3 (1) and (6), p. 191, and the corollary
  at the end of §8.6, p. 226. These give the general continuation and the
  root-hyperplane form used by the line reduction.
- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein
  series*, Clay Math. Proc. 13 (2011), §2, p. 311, for `A²_P` and the imaginary
  parameter twist in (1), and Proposition 6, p. 329, for holomorphy on `i𝔞_P^*`.
- C. Mœglin and J.-L. Waldspurger, *Spectral Decomposition and Eisenstein Series*
  (1995), I.2.18, p. 39, for the unitary cuspidal pairing. The conclusion is the
  specialization of II.1.5, pp. 85–86, IV.1.8, IV.1.9 (b)–(d) and IV.1.11 (a)–(b),
  pp. 140–141, on the line of the cuspidal datum
  `(GL_(r+1) × GL_(t+1), π ⊗ (π')^∨)`.
