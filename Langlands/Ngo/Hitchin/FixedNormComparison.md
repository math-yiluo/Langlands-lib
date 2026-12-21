# Character evaluation of the algebraic norm

This is a derived comparison for the component calculation in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Proposition 4.10.3,
pp. 72–73, and the norm in *Fibration de Hitchin et endoscopie*, Lemma 6.6,
pp. 30–32. It relates the sum of simultaneous deck and lattice translates
to the product in a regular torus chart.

`sheet_ext` tests a restricted unit after every change of test and on every
lift to the cover. Taking the pullback of the test to the cover and its
tautological lift recovers the original unit. Applying this to each
coordinate and using the power decomposition gives `power_sheet_ext`.
These arguments apply to arbitrary test schemes.

Let $b$ be a basis of cocharacters. The perfect pairing gives a character
$\chi_i$ whose pairing with $n$ is the $i$-th coordinate of $n$ in $b$.
`sheet_sum_action` evaluates the $i$-th projection of the sum of translates
on one sheet. Expanding the matrix of the action and using inverse pullback
on units gives exactly the product over $g$ and $j$ with exponents
$\langle\chi_i,\rho(g)b_j\rangle$ on the $g$-translated sheets.

`IsChartMap` asks that a given map from the centralizer to the induced
group evaluate on each regular lift by the characters $\chi_i$ of its
chart. Suppose a common model embeds into the induced group, the
centralizer composite has this property and the norm composite is the
sum of translates. Under the stated deck compatibility, transitivity and
étaleness hypotheses, `comparison_of_chartMap` gives `IsNormComparison`.
Indeed the framed norm restricts naturally and is independent of the lift.
On each new lift the preceding character calculation therefore identifies
both sections, and the monomorphism detects their equality. For the full
fixed group the norm composite is `PowerCoordinates.fixedNorm_inclusion`.
The criterion assumes the centralizer map and its character formula.
