# Reduction of the discrete-series realization criterion

`DiscreteSeriesRealizationReductionStatement` assumes the coefficient
asymptotics theorem and the algebraic subquotient theorem. It asserts that
for every real reductive group of inner type equal to its zero group,
an irreducible admissible Harish-Chandra module with strictly positive
normalized ordinary exponents on the nonzero closed chamber of a minimal
pair has a discrete-series Hilbert realization. The exponent condition
concerns the **real parts** of all the exponents. The input module lives
in universe `w'`, the inducing space in the subquotient theorem in universe
`0`, and the discrete-series Hilbert space in arbitrary universe `w`.

This implication separates the analytic expansion and algebraic embedding
inputs of the realization argument. The subquotient theorem (Wallach,
*Real Reductive Groups I*, 1988, 3.5.6, pp. 88–91, and 3.9.4, p. 100)
and `subquotientGlobalization` furnish an admissible Hilbert realization
unitary on the maximal compact. The comparison with ordinary coinvariants
uses the opposite chamber for its matrix coefficients. Strict positivity
then gives the strict decay required by the normalized integrability
criterion at $p=2$. The final passage uses
`DiscreteSeriesOfSquareIntegrableCoefficientsStatement`.

For the comparison and discrete-series argument see Borel–Wallach,
*Continuous Cohomology, Discrete Subgroups, and Representations of Reductive
Groups*, second edition (2000), IV.2.5, pp. 79–80, IV.3.2, p. 81,
IV.1.7 and IV.1.9, pp. 77–78, and IV.3.5, p. 83. The conditional form
here expresses the dependencies in terms of the two indicated Library
statements.
