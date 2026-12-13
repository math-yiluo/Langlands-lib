# The absolutely convergent expansion on the open chamber

`exists_chamberCoefficientExpansion` gives the chamber part of the expansion
for a smooth centre-finite, `K`-bifinite function. It uses the minimal split
coordinates given by a central basis and the negatives of the simple roots.
This is the positive-chamber convention of Casselman–Miličić (1982), §5, with
the exponent normalized by subtracting the half-sum of positive roots in
the term.

The holomorphic chamber jets have a finite central exponential-polynomial
expansion whose coefficient solutions admit absolute series in the root
coordinates. The order-zero jet is evaluation on compact translates. Taking
its linear functional for each pair of compact factors gives the original
function on the open chamber. The theorem
`compactTranslateJetEvaluation_chamberLogarithmicJets` gives that evaluation
identity at every real split point.

The natural shifts in the root coordinate weights are negatives of
nonnegative integer combinations of simple roots. The support is thus
covered by finitely many translates of the negative positive-root monoid,
which gives finiteness of leading exponents and domination of the support by
those exponents.
