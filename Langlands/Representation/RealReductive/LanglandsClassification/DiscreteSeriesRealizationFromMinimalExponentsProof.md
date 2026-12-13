# Discrete-series realization from strict ordinary minimal exponents

`discreteSeriesRealizationFromMinimalExponents` realizes a module as
the Harish-Chandra module of an irreducible discrete series. The group is of inner type and equals
its zero group. The hypothesis on the irreducible admissible module
concerns its normalized ordinary coinvariants at one minimal pair.

The algebraic subquotient theorem and subquotient globalization give
a Hilbert realization with unitary compact action. Consider its coefficients
on smooth compact-finite vectors. On the opposite chamber each exponent
in the expansion is bounded in real part by a maximal one, say $\mu$.
The polynomial at $\mu$ yields the normalized character $\mu$ on the
original ordinary coinvariants. For each nonzero opposite chamber vector
$H$, the hypothesis gives $\operatorname{Re}\mu(-H)>0$, hence
$\operatorname{Re}\mu(H)<0$. This gives the strict bound required for
square integrability. See Borel–Wallach, *Continuous Cohomology, Discrete
Subgroups, and Representations of Reductive Groups*, second edition (2000),
IV.2.5, pp. 79–80, IV.3.2, p. 81, and IV.1.7, p. 77.

In Lean, `memLp_coefficient_of_chamber_bound` performs the comparison.
For each continuous center-finite, $K$-bifinite coefficient,
`ParabolicPair.exists_chamberCoefficientExpansion` gives an expansion
with finitely many leading exponents. `ParabolicPair.growthCriterion`
controls the closed chamber, including the walls. At $p=2$ the shift
$(1-2/p)\rho$ vanishes, so strict negativity on rays detected by a
positive root gives the hypothesis of
`CoefficientExpansion.memLp_of_strict_leadingExponents`. This yields
square integrability for the chosen Haar measure on the zero group.
These are the chamber expansion and growth and integrability results
of Casselman and Miličić, *Asymptotic behavior of matrix coefficients
of admissible representations* (1982), §§5 and 7, pp. 890–892, 898–899
and 903–906, in the normalization of the coefficient expansion.

Fixing a nonzero first vector gives an injective coefficient map into
$L^2$ of the zero group. Lean uses direct coefficients with right translation.
Inversion identifies this construction with inverse-argument coefficients
and left translation. The pulled-back inner product gives a unitary
globalization that embeds isometrically in the regular representation.
Irreducibility and square integrability give the discrete series, and
transport to universe `w` preserves the equivalence with the original
module in universe `w'`. See Borel–Wallach, IV.1.9, pp. 77–78, and
IV.3.5, p. 83.
