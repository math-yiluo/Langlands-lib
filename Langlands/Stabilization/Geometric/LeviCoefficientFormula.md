# Individual geometric coefficients at large sets of places

Arthur, *A stable trace formula I. General expansions*, §10, Proposition
10.3, pp. 137–141, passes from two identities of forms to (10.10) and
(10.11). `LeviCoefficientFormulaStatement` is this deduction including
the comparison of forms from `LeviLevelComparison`. It takes
`EndoscopicLevelFormsStatement` as an input for the expansions of the
full-group terms and for auxiliary pairing in (10.12).

Here $V$ contains both the ramified places and the exceptional places for
the fundamental lemma of Assumption 5.2. The two finite sets are parameters.
The availability of `CoefficientInputs` for a fixed test is required only
for sufficiently large $S$ with every added place outside both sets.
Applying the result with a smaller $V$ requires these hypotheses there,
including the good-place bound or renewed local input at the additional
places. No identification of the two exceptional sets is used.

The orbital coefficients must be supported on the extended sets, which
must be discrete on bounded supports. Orbital local variation is assumed.
`CoefficientInputs` gives the constant terms, `GapData` and the product
hypotheses. In particular the ordinary expansion in the quasi-split case,
the smaller auxiliary stable expansions, Levi descent of the weights,
local product and transfer identities, admissibility on the terms that
contribute, and the smaller quasi-split elliptic vanishing are those of
`GapData`. Products in the full extended elliptic domains on $S$ project
into the extended orbital sets on $V$. For a proper Levi they project into
its extended elliptic sets as in the sums on p. 138. A stable product on a
proper Levi has stable first factor. These support and comparison inputs
are hypotheses here.

The conclusion `OrbitalLevis.EndoscopicFormula` uses the unit for the
full group, the adjoint restrictions on the proper Levis and the Weyl
ratios $|W_0^M|/|W_0^G|$. In the quasi-split case the proper stable sum
is zero outside the stable domain. The lower bound on $S$ may depend on
the chosen coordinate. There is no uniform threshold over the complete
extended basis.
