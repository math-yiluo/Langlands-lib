# Separation by the rotation trace table

`cyclicGermTraceSeparation` proves that a binary table pairing determines
the complex coefficients of a germ expansion. For a natural number \(s\),
index the coefficients by partitions \(\beta\) of \(s\) and take all
ordered block shapes \(\alpha\) of \(s\) as tests. Suppose \(T(\beta,\alpha)\)
is a fixed nonzero complex scalar times the number of tables with row sums
\(\alpha\), column sums the increasing parts of \(\beta\), and entries in
\(\{0,1\}\). Then the function sending a coefficient family \(g\) to the
values \(\sum_\beta g(\beta)T(\beta,\alpha)\) is injective.

The proof identifies the binary table count with `incidenceCount` using
`howeGermTraceTables` at scale \(1\). The weight of a column is \(1\)
when all its entries are binary and \(0\) otherwise. Every table entry
is bounded by its row sum, so passing from natural entries to the
bounded entries of `MarginTable` preserves both the margins and weights.
After cancellation of the common scalar, the equalities give
equality of `howeGermShapePairing` for all shapes. Each degree-\(s\)
monomial coefficient of `howeGermPolynomial` is the pairing for the
shape of its positive exponents. The other coefficients vanish by
homogeneity. Injectivity of `howeGermPolynomial` gives equality of the
families.

The statement combines the binary counts in Waldspurger's V.11 with
the linear independence used in VIII.1. The proof uses the elementary
symmetric polynomials with the parts of \(\beta\) as their degrees.
[Waldspurger, *Sur les intégrales orbitales tordues pour les groupes
linéaires. Un lemme fondamental*, V.11, pp. 877–878 and VIII.1, p. 891](https://doi.org/10.4153/CJM-1991-049-5)
