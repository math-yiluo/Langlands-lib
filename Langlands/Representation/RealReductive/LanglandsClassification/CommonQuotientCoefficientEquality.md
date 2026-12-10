# Coefficient equality from a common Harish-Chandra quotient

`CommonQuotientCoefficientEqualityStatement` takes two admissible Fréchet
representations, maps from their Harish-Chandra modules to a common
\((\mathfrak g_{\mathbb C},K)\)-module, and a continuous linear functional on
each representation. Assume the functionals agree on pairs of Harish-Chandra
vectors with the same image in the common module. The group coefficients of
each such pair are equal everywhere.

The proof `commonQuotientCoefficientEquality` writes a group element as
\(k\exp Z\). Along \(k\exp(tZ)\) the difference of the two coefficients is real
analytic, by `analyticAt_matrixCoeff_exp` and translation of the parameter.
Differentiation replaces each vector by its image under the Lie action of
\(1\otimes Z\). The two vectors continue to have the same image in the common
module, since the maps intertwine the Lie action. At \(t=0\) the functionals
agree after compact translation, since the maps intertwine \(K\). Induction
gives zero for every derivative at \(0\), so the coefficient difference
vanishes identically.

The argument applies the coefficient analyticity of Knapp, *Representation
Theory of Semisimple Groups* (1986), Theorem 8.7, printed pp. 211–212, to the
common quotient relation. Compare Wallach, *Real Reductive Groups I* (1988),
Theorem 3.4.11, printed pp. 85–86, for analytic determination of coefficients
under a linear intertwiner.
