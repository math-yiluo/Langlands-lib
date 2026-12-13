# A weighted integral criterion for bifinite coefficients of connected limits

`connectedLimitWeightedReduction` proves `ConnectedLimitWeightedReductionStatement`
at universes `u`, `v`, `w`. It deduces
`ConnectedIrreducibleLimitCoefficientsStatement` from two hypotheses.

* `ConnectedLimitCharacterBoundStatement` supplies a regular character
  representative $\Theta$ for each irreducible Hilbert realization of a limit
  of discrete series of a connected linear real reductive group, with
  $\sqrt{|D|}\,|\Theta|\le B$ on the regular set.
* `WeylDiscriminantWeightIntegrableStatement` for connected groups supplies a
  nonnegative real $r$ for which $\Xi(1+\sigma)^{-r}|D|^{-1/2}$ has finite
  extended integral over the zero group. Here $D$ is the Weyl discriminant,
  $\Xi$ is the spherical function, and $\sigma$ is Cartan length.

The conclusion is that every coefficient of a compact-finite vector and a
continuous linear functional whose joint space of compact translates is
finite-dimensional belongs on the zero group to $L^p$ for all real $p>2$.
The Hilbert norm need not be invariant, and the limit parameter may be
degenerate.

## Origin and proof

Knapp, *Representation Theory of Semisimple Groups* (1986), Theorem 12.26(a),
printed pp. 460–462, uses the bound on the character numerator on all Cartans
and Theorem 12.23, p. 456. The coefficient criterion is Theorem 8.53(a),
p. 260. The argument here uses smoothed traces to pass from the two hypotheses
to the coefficient criterion. It needs no uniform estimate for the compact
average of the reciprocal discriminant.

Connectedness gives inner type. The compact Cartan in the limit parameter
makes the zero group the full group and the split Lie component trivial.
Admissibility follows from the translation construction. Fix Iwasawa
coordinates and a Borel Haar measure on the zero group.

`exists_weighted_character_integral` majorizes $|\Theta|$ by
$(B+1)|D|^{-1/2}$ in the extended nonnegative reals. At singular points the
right side is infinite because $B+1>0$. The geometric hypothesis thus gives
finite integral of $\Xi(1+\sigma)^{-r}|\Theta|$.

In `bifinite_bound_of_weighted_character`, choose one finite-rank compact
average $P$ reproducing the coefficient on both sides. For each smooth test
$f$, `smoothedTrace_bound` bounds the trace of $Pπ(g)Pπ(f)$ by a constant
times $W_r(g)=\Xi(g)(1+\sigma(g))^r$. The spherical product formula enters
through averaging the test. The constant may depend on $f$. Since $W_r$ is
comparable under compact translations, `coefficient_bound_of_smoothed`
gives a bound by a constant times $W_r$ for the original coefficient.
Finally `polynomialXi_memLp` supplies the integrability of $W_r$ by Cartan
shell estimates, and the coefficient is continuous. Norm comparison gives
the result.
