# Restricting the standard operator to a coarser level

`FixedBlock.inclusion` realizes one space of compact-open fixed vectors inside
another using injectivity and the characterization of the range. The same
linear lifting argument applies whenever the image lies in the prescribed
range. Finite dimensionality of the domain gives continuity.

`StandardIntegral.compare` compares any two continuations with compatible
coordinate inclusions, under the stated factorization, compact subgroup and
lattice hypotheses. It uses the following consequences of the definition of
`StandardIntegral`.

* With the ambient Haar measure fixed, the two Haar measures on the intersection
  are proportional. The quotient integration formulas give the inverse change
  on quotient measures. This accounts for a single nonzero constant.
* The source factorization determines each function on the radical quotient.
  The smooth dual separates vectors, since compact open subgroups are cofinal.
  Thus the compact values of the output section are unique, and the target
  factorization recovers the whole section.
* For an input fixed by the coarser level, translating the compact argument
  on the right by a level element preserves the quotient integrand. Indeed,
  the compact factor in the source factorization can be translated by the
  same element. Uniqueness of weak integrals and target covariance then give
  level invariance everywhere. This puts the output in the required range.
  Scaling each scalar integral changes the quotient measure and gives the
  corresponding operator at the coarser level.

In particular the interior of the finer integral domain lies in the coarser
one. Near the convergence witness for the finer fraction, both denominators
can be made nonzero simultaneously by `ComplexTwist.exists_nearby`. On that
open set uniqueness identifies the restricted operators up to the measure
constant. `IntertwinerFraction.compare_values` propagates the equality to all
common regular unitary arguments. This argument is internal to the definitions
of the fractions and their continuations.
