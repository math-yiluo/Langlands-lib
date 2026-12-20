# Cancellation in the comparison of single orbits

`LocalLieFamily.OrdinaryChart.normalizedTerm` is the term at the
constant hyperspecial facet test in `WeightedFacetIndependenceStatement`.
The comparison of Waldspurger, *Endoscopie et changement de caractéristique.
Intégrales orbitales pondérées*, §§5.2, 7.3 and 8.5, uses the facet mass
and a centralizer normalization. We use the unit integral of Halleck-Dubé,
§16, p. 150, to isolate the factors that depend only on the graded label.

For a standard family, `normalizedTerm_eq` expresses the term as
\[
  h^{-1}\left(|D(X)|^{1/2}\,\operatorname{toReal}(n)\right),
\]
where \(h\) is the positive compact ratio of the chart and \(n\) is the
weighted double-coset count of `WeightedCount`. The hyperspecial mass
cancels within each field by `LieSumData.facetTerm_eq`. Neither the
special fibre dimensions nor their point counts need to be compared.

Given a common graded toral label and the good-prime and rank bounds,
`ratio_eq` recovers the same centralizer ratio in both fields. The conjugate
toral charts reconstruct the character lattice action, and `equal_index`
compares the relative indices of the torus subgroups. Combining these
facts gives the ratio equality by `compactRatio_match`.

`normalizedTerm_eq_iff` uses `discriminantFactor_eq` and the nonvanishing
of every root at the regular parameter. Cancelling both factors gives
equivalence with equality of the real values of the two counts. The counts
are extended nonnegative reals and `toReal` sends infinity to zero. This
equivalence uses no finiteness assertion. Equality of the extended counts
is sufficient. The ordinary class coordinates determine which counts
need comparison in the field-independence assertion. The cancellation
itself holds for every pair of ordinary classes in the indicated charts.
