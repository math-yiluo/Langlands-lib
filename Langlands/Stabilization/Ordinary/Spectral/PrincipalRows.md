# The principal contribution in the stable spectral sum

In *A stable trace formula I*, p. 89, Local Theorem 2′(b) gives two
properties of the compound stable weighted forms for a quasisplit
group. They vanish away from the principal datum of the Levi, and at
the principal datum they are stable. The remark on p. 143 uses this
to pass from (10.17) to (10.18).

`Site.PrincipalRows` assumes these two properties for a family of
linear forms on the level tests. It identifies the rows with elliptic
classes of a quasisplit setting unramified outside the level and
assigns each a realized representative. The weights are the global
coefficients \(\iota\). Existence of a principal row and the unit
coefficient for a self class are explicit hypotheses.

By `DiscreteInduction.isSelf_iff`, any two principal representatives
determine the same global elliptic class. Forgetting the level is
injective on classes, hence `PrincipalRows.unique` identifies their
rows. `PrincipalRows.evaluate` discards every other summand and
cancels the principal weight. The remaining integral inherits
integrability from `SpectralRows.Absolute`. On an unstable test its
integrand vanishes pointwise by the kernel condition on the principal
forms.

`StableExpansion.principal_sum` applies this calculation to all the
Levis in a given expansion. With the left side of (10.17) as its
value this gives the reduction to (10.18), using the labels, measure,
coefficient and form of the principal row. `lowerNull_weighted`
uses such expansions at the immediate targets, with their shifted
radii. The difference of the two stable values there equals the
residual of the difference series, so it vanishes on the unstable
subspace required for matching.

These deductions assume the expansions and the realization of the
local conclusions at the level. They do not establish Local Theorem
2′ or identify the row data for any particular Levi.
