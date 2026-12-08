# Joint continuation of the cuspidal-pair Eisenstein series at universe zero

`Langlands.Global.CuspidalPairEisenstein.cuspidalPairEisensteinJointContinuationUniverseZero`
proves `Langlands.Global.CuspidalPairEisensteinJointContinuationUniverseZeroStatement`.
For a number field in `Type` with compact additive adelic quotient and a section
of an actual cuspidal pair with unitary central characters, the theorem gives
a continuation that agrees with the Eisenstein sum on a right half-plane.
One power of \(s-s_0\) clears the poles near \(s_0\)
for all adelic points and gives a jointly continuous family that is holomorphic
in \(s\) and invariant under left translation by rational points. On the imaginary
axis the exponent is zero and the local family agrees with the continuation
at the centre.
[Statement](CuspidalPairEisensteinJointContinuationUniverseZeroStatement.md)

## Proof

The proof applies `cuspidalPairEisensteinJointContinuationFromGeneral` to
three theorems.

1. `eisensteinMeromorphicContinuation.{0}` gives a locally meromorphic
   continuation into Fréchet spaces of smooth functions invariant on the right
   under an open subgroup of the finite adelic group, with one growth
   exponent for all derivatives. The continued values on each local domain
   of holomorphy are automorphic forms.
   [Meromorphic continuation](../AdelicEisensteinContinuationProof.md)
2. `eisensteinJointRootHyperplane.{0}` supplies a product of root forms that
   clears the poles with a jointly continuous numerator.
   [Joint root-hyperplane clearing](../AdelicEisensteinJointRootHyperplaneProof.md)
3. `eisensteinImaginaryAxisHolomorphy` supplies holomorphy at imaginary parameters
   for square-integrable inducing data. Its holomorphy domain contains the entire
   imaginary parameter space and works for every adelic point.
   [Imaginary-axis holomorphy](../AdelicEisensteinImaginaryHolomorphyProof.md)

The reduction identifies the actual sum with the group-scheme Eisenstein
series on the line carrying the twist \(\delta_P^{s/N}\), where \(N\) is the
sum of the two block sizes. The root forms through a point on the line
restrict to nonzero multiples of \(s-s_0\). For the imaginary-axis clause,
the square-integrable twist theorem removes the unitary exponents of the
block central characters. An imaginary parameter translation returns
holomorphy to the original section. The reduction concludes
`CuspidalPairEisensteinJointContinuationStatement.{0}`, the defining value of
the target.
[Three-premise reduction](CuspidalPairEisensteinJointContinuationFromGeneralStatements.md)

## Number-field universe and applications

`IsSquareIntegrableInducedForm` and `RestrictionSplitCentre.canonicalMeasure`
take `F : Type` because the Weil restriction to `ℚ` is formed within one
universe. The comparison, line regularity and the first two clauses work
with `F : Type u`.

Applying `cuspidalPairEisensteinHolomorphyReduction.{0}` gives
`CuspidalPairEisensteinHolomorphyStatement.{0}` by integration over the compact
unipotent quotient. The coefficient reduction at `.{u}` requires joint
continuation at `.{u}`. The boundary nonvanishing results
`cuspidalPairBoundaryNonvanishingEnlarged_of_eisenstein`,
`cuspidalPairEisensteinDerivation` and `cuspidalPairBoundaryNonvanishingReduction`
carry the same field universe through their premises. At field universe zero,
the boundary nonvanishing conclusion supplies a premise of
`cuspidalPartialPairOrderOne_of_pairPole`, `cuspidalIsobaricPoleOrderReduction`
and `cyclicCuspidalFiberReduction`.
[Coefficient holomorphy reduction](CuspidalPairEisensteinHolomorphyReduction.md)

## Sources

- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein
  series*, J. Amer. Math. Soc. 37 (2024), Theorem 2.3 (1) and (6), p. 191, and
  the Corollary of §8.6, p. 226, give the continuation and the
  root-hyperplane form.
- E. Lapid, *On Arthur's asymptotic inner product formula of truncated
  Eisenstein series*, Clay Math. Proc. 13 (2011), §2, equation (1), p. 311,
  gives the square-integrable inducing data and the exponential twist.
  Proposition 6, p. 329, gives holomorphy at imaginary parameters.
- C. Mœglin and J.-L. Waldspurger, *Spectral Decomposition and Eisenstein
  Series* (1995), II.1.5, pp. 85–86, and IV.1.8, IV.1.9 (b)–(d) and
  IV.1.11 (a)–(b), pp. 140–141, give the corresponding cuspidal statements.
  The parameter line here is the one used in F. Shahidi, *On Certain
  L-Functions*, Amer. J. Math. 103 (1981), §5, proof of Theorem 5.1, p. 351.
