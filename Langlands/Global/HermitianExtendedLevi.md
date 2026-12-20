# Right multiplication and level multipliers

This module gives two transformation laws for `planeThetaDiscrepancy`.
They come from the rational action on a diagonal Hermitian space extended
by a hyperbolic plane and the Fourier density of its Hermitian value.

## Rational right multiplication

Testing in the diagonal block and on each of the two hyperbolic axes gives
`extendedFramePair_separates` for unit diagonal entries. Thus preservation
of the pairing implies commutation with right multiplication, even though
the isometries were defined using linearity over the base alone. This
applies after both scalar extensions.

A rational unit $t$ permutes the punctured rational lattice. Commutation
with each isometry therefore gives invariance of the averaged counting
measure. Here finiteness of the theta measure on compact sets ensures that
the ambient averaging measure is finite. On the phase side the regular
trace identity $\operatorname{tr}(uv)=\operatorname{tr}(vu)$ gives the
frequency permutation $s\mapsto ts\theta(t)$ of `frameLeviFrequency`.
Changing variables by `continuousPlaneRight` and reindexing the sum proves
`planePhaseIntegralSeries_levi`. Together the two invariances give
`planeThetaDiscrepancy_levi`.

## Functions of the level class

`planeLevelMultiplier` multiplies a test by the pullback of a continuous
function $g$ on the compact quotient of level rows. A density for the test
then gives a density for this product by multiplication by $g$. When both
tests are integrable with summable phase integrals over a division algebra,
`planePhaseIntegralSeries_multiplier` identifies the phase series of the
product with the original series times $g(0)$. The proof evaluates the new
density at the origin by uniqueness of limits of periodized kernel integrals.

Each summand in `planeThetaMeasure_eq_sum` is concentrated on a rational
level by `planeProjection_level`. Its image in the quotient is zero by
`planeLevelRow_of_level`. Hence the theta integral transforms by the same
factor. For a nonempty diagonal block with symmetric unit entries and an
involution of the second kind, `planeThetaDiscrepancy_multiplier` combines
these identities when the original and multiplied tests are both row
Schwartz–Bruhat. In particular a multiplier with $g(0)=1$ preserves the
discrepancy under these hypotheses.
