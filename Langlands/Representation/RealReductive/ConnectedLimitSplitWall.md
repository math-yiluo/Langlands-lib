# The split wall formula for a connected limit of discrete series

`hasLimitSplitWallFormula` treats a topologically connected group satisfying
`IsConnectedRealPoints`. The inverse Cayley Cartan of the real root triple
is the compact Cartan in `IsLimitOfDiscreteSeries`. For a point on the
specified rank-one wall, the theorem gives `HasLimitSplitWallFormula` for
any local regular trace density of that limit. The group has the separation,
countability and Borel hypotheses of the character results. The Weyl groups
in the sums have chosen finite enumerations.

The formula uses a regular seed parameter $\lambda+\mu$ in the given
chamber, with $\mu$ dominant and analytically integral. At each inverse
Weyl index take the signed compact terms `discreteSeriesWallCoefficient`
at a compact logarithm of the wall point. Multiply them by the diagonal
entry `wallShiftFactor` of the finite tensor representation at that point.
Apply `splitWallCoefficient` to this family, taking the reflected difference
and denominator ratio with the negative-rate cut of the seed. These are
coefficients of the based expansion at the transported **target** parameter
$\lambda$. It holds near every positive displacement along the coroot for
transverse variables in a common neighborhood of zero. The witness includes
the shift, logarithm, chamber basis and tensor weight basis. The diagonal
entries remain in the formula.

The proof uses the tensoring image in `IsLimitOfDiscreteSeries` and
`exists_discreteSeriesCayleyWall` for its seed. Compact Cartan exponentiation
gives the logarithm and shows that the base point is compact. Changing Haar
measure preserves the seed character. The split Lie component is zero, so
the test spaces agree for the two character choices. For each finite family
of comparisons, `nonempty_tensoringCharacterProjector` gives a central element
and the local trace derivative. Inverse Cayley transport of the compact
weights and the lowest weight of the finite factor give a unique shift basis
by `hasCartanWallShiftBasis_of_transport`.

`translatedSplitWall_of_seedProjectors` takes as comparison characters the
finite list of all shifted seed exponents. Uniqueness of local trace densities
on the regular set permits using the prescribed density throughout. The result
then follows from `translatedSplitWallExpansion` and the reflection identity
`splitWallCoefficient_mul_wallShiftFactor`.
