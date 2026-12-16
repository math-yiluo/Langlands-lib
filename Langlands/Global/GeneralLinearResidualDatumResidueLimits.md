# Separating weighted residues of the translated block sum

`DatumGramContour.weightedResidue` applies `HeightIntervalChart.transverseResidue`
to the product of a coefficient with its two Laplace factors. The definition
uses a filter limit. Its value is used here only after proving convergence.

`HasTranslatedGapLimits` requires convergence of the full block sum after
multiplication by the singleton gap along the punctured transverse line, for
every target translation with source translation zero. At a parameter with
distinct entries, `weylOrder_injective` gives distinct limiting tuples for
the height characters. Applying `HasHeightShiftLimits.coefficient` separates
the weighted limits. Multiplication by the continuous translation factors and
finite summation then give `HasTranslatedGapLimits.transverseResidue_eq` for
arbitrary source and target translations.

On an interval plane, `ae_separated_centres` distinguishes different intervals
by imaginary parts almost everywhere. The strictly decreasing real exponents
distinguish the slots within one interval. Thus `groupedEntry_transverseResidue_eq`
replaces the residue in the grouped integral by the translated sum of weighted
residues under the almost-everywhere translated limit hypothesis. The proof
uses almost-everywhere congruence and leaves the sum inside the integral.
