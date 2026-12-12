# Tempered realization via imaginary induction from discrete series

`temperedRealizationFromDiscreteSeriesInputs` proves the tempered realization
criterion from the ordinary minimal coinvariant theorem, the strict-exponent
discrete-series realization criterion on the zero Levi, and temperedness of
unitary induction.

The proof applies `imaginaryFaceZeroLeviQuotient` to the normalized minimal
exponents. Langlands decomposition gives inner type for the zero Levi. The
irreducible quotient has an infinitesimal character and is admissible by
`centralCharacterAdmissibility`. The strict exponent
condition realizes it as a discrete series, which is unitary on the whole
zero Levi because that group equals its own zero group. Composing with the
Harish-Chandra equivalence gives the covariance required by parabolic
Frobenius reciprocity. The resulting intertwiner into normalized induction is
nonzero by its evaluation map, so irreducibility makes it injective.

Normalized induction is admissible by
`ParabolicPair.isAdmissible_normalizedInduction_of_isIrreducible` and is unitary
by `ParabolicPair.isUnitary_normalizedInduction` because the split exponent is
imaginary. The tempered induction premise then gives temperedness.
`temperedHarishChandraSubmoduleRealization` realizes the embedded module in the
specified carrier universe and preserves its tempered coefficient bounds.

This follows Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, second edition (2000), IV.3.4 and
IV.3.5, printed pp. 82–83, and IV.3.7, printed pp. 83–84. The proof uses
the ordinary coinvariant map and builds the Hilbert subrepresentation from the
closure of the Frobenius image.
