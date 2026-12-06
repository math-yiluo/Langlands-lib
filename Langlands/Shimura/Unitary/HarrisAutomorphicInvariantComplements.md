# Invariant complements for fixed-character Harris automorphic forms

`HarrisAutomorphicInvariantComplementsStatement` asserts that for a division
datum with Harris signature charts, every subspace of the fixed-level
automorphic forms of a given positive real scalar character that is stable
under the archimedean centralizer and the complexified Lie algebra has a
complement stable under both actions. It applies to every compact open finite
level and every character of the positive real scalars.

`harrisAutomorphicInvariantComplements` proves this using the compact chart
quotients of `HarrisCompactArithmeticComponents` and the smooth restrictions
of `HarrisAutomorphicChartRestriction`. This extends the component pairing and
Casimir argument of `HarrisTaylorCMAutomorphicInvariantComplements` to the
normalized adelic charts for arbitrary Harris signature data.

The proof sums the Haar pairings of the restricted forms over the finite chart
index. The resulting pairing is definite by injectivity of chart restriction
and nonnegativity in each summand. Right translation preserves the pairing on
each unitary quotient. The archimedean centralizer decomposes into a compact
unitary factor and a positive scalar, so its action scales the pairing by the
squared absolute value of the character on that scalar. Real Lie directions
in the multiplier kernel act by skew-adjoint operators. The remaining real
direction acts by the derivative of the scalar character if the form space is
nonzero, and gives the scalar correction in the adjoint identity for the
complexified Lie action.

`exists_harrisNormOneAdaptedCasimir` supplies directions spanning the
multiplier kernel. The sum of squares of their operators is symmetric for the
pairing and preserves each Lie-stable subspace. The Casimir identity and the
compact and enveloping-center finiteness of automorphic forms give a monic
annihilating polynomial for each form. Each polynomial kernel injects into a
finite product of polynomial kernels on the compact unitary quotients, where
`finiteDimensional_harrisUnitarySmoothQuotient_squareSumKernel` gives finite
dimension. The invariant complement follows from
`hasInvariantComplements_of_finite_polynomialKernels`.

`exists_harrisLevelForms_centralCasimir` records the same polynomial finiteness
properties for the unitary relative pair. The compact directions of the adapted
Casimir map to the compact Lie subalgebra through the norm-one tangent chart.
Subtracting twice their square sum gives the action of the central enveloping
element on the underlying smooth functions. Injectivity of the smooth embedding
then gives commutation with the unitary Lie action on fixed-level forms.
