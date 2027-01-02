# Transfer comparisons on the stable coefficient support

This is a support restriction for the comparison of unipotent sums in
James Arthur, *A stable trace formula II. Global descent formulas*, §6,
(6.6)–(6.9), pp. 79–82. The finite source rows come from the proper and
residual terms of *A stable trace formula I. General expansions*, (7.3),
p. 94. The ordinary evaluation may include the rational component sum
of II (2.8), p. 25.

Fix a coefficient case $A$ in the resolved family, a datum map $M$ at
a rational class $z$ and a function $V$ evaluating an ordinary transfer
row. The evaluations use `hm : A.C.proper.Matches`, which supplies test
transfers and basis matching for every proper representative and all its
stable basis labels. The recursion on related stable labels gives
`stable_coeff`, identifying the stable coefficient of a matched source
with that of the corresponding parameter and unipotent index.

`DatumMap.Supported` asks for two identities. An unmatched source with
nonzero stable coefficient must have zero evaluated transfer. At a
matched source over $(j,u)$ with nonzero parameter coefficient, the
evaluated transfer must be the phase times the two transfer factors,
divided by the number of data over $j$. These two additional identities
impose no condition where the stable coefficient vanishes. The full
proper matching hypothesis remains in force.

`Supported.assignment` additionally assumes `hc : A.C.EllipticComparison`,
Global Theorem 1 of I, p. 94, for this coefficient case. Its support
clause puts every nonzero quasi-split residual row on the extended
elliptic domain in the stable subset. In noncentral descent the case
is the strictly smaller descendant, so `Presentation.comparison` can
supply `hc` by strict induction, as in II, p. 82.

With `hc` the construction reads the source of each actual row.
The range of the source index is precisely the stable coefficient support,
so the first identity applies to each unmatched row. For a matched row,
`Correspondence.coeff_eq` carries nonvanishing to the parameter. The
equivalence `fibreEquiv` gives the same divisor for the source fibre over
$(j,u)$ as for the datum fibre over $j$. This supplies the transfer part
of the assignment. `Correspondence.normalized` gives its coefficient
sum, including the empty sum for a zero coefficient.

For a measured presentation with simply connected derived quotient,
`MeasuredOrbit.Line.supported` applies `Line.evaluate` to each relevant
proper or principal test transfer. The comparison then uses a single
ordinary coordinate multiplied by the scalar relating the transported
ordinary vector to the ambient basis vector. For a line obtained from
orbital matching, this scalar is the ratio of orbital measures.
