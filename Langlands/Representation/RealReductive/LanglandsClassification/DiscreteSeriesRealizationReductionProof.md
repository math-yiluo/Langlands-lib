# Realization from strict minimal exponents under two hypotheses

`discreteSeriesRealizationReduction` assumes the coefficient asymptotics
and the algebraic subquotient theorem. It proves the realization criterion
for inner-type groups equal to their zero group. The module is irreducible
and admissible, and the strict inequalities are for ordinary normalized
coinvariant exponents at a single minimal parabolic.

1. `exists_hilbertGlobalization_of_algebraicSubquotient` uses the algebraic
   subquotient hypothesis with inducing space in universe `0` and the
   subquotient globalization theorem. This gives an admissible Hilbert
   representation with unitary compact action in the group universe `v`,
   together with the module equivalence. See Wallach, *Real Reductive
   Groups I* (1988), 3.5.6, pp. 88–91, and 3.9.4 and 3.9.7–3.9.9,
   pp. 100–103.
2. Equip the zero group with its Borel structure and Haar measure.
   `memLp_coefficient_of_strict_exponents` applies the assumed asymptotics
   on the opposite chamber and compares the coefficient exponents to
   ordinary split characters. The strict inequalities imply square
   integrability of every coefficient of smooth compact-finite vectors.
3. `discreteSeriesOfSquareIntegrableCoefficients` uses the right regular
   representation and a change of Hilbert carrier to give an irreducible
   discrete series in the specified universe `w`. Its canonical
   Harish-Chandra module is equivalent to the original one in universe `w'`.

For steps 2 and 3 see Borel–Wallach, *Continuous Cohomology, Discrete
Subgroups, and Representations of Reductive Groups*, second edition (2000),
IV.2.5, pp. 79–80, IV.3.2, p. 81, IV.1.7 and IV.1.9, pp. 77–78, and
IV.3.5, p. 83. Using direct coefficients with right translation corresponds
by inversion to using inverse-argument coefficients with left translation.
