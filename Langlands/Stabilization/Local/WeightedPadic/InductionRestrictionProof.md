# Restriction of a twisted trace form along induction

The theorem `inductionRestriction` proves `InductionRestrictionStatement` by
applying `from_criterion` to `normalizedExponentAnalyticTempered`, the analytic
criterion for normalized Jacquet exponents. The private lemma `from_criterion`
uses this criterion through `inducedTempered`. For every inducing datum,
every compatible compact picture
and each parameter $s$, this gives finite length, an invariant positive form
preserved by the twisted origin, and analytic temperedness of all irreducible
subquotients. The same criterion applies on both sides of induction. It turns
analytic temperedness on the Levi into the weak exponent inequalities and
turns the induced inequalities back into analytic temperedness on the group.

The three properties of the induced representation supply the hypotheses
of `inductionRestrictionReduction`. That theorem uses the extension of the
induction identity to reducible tempered data. For a family induced from a
Levi of $N$, induction in stages at outer parameter zero gives a single
composite chart in $M$ with the original parameter $s$. The dimension of
the inducing group stays unchanged, so a generator of `proper N` maps into
`below M (Lie.dimension N.G)`. The parameter identity also preserves the
finite phase expansion of a good form on each family.

For a given level $H$ in $M$, compact restriction supplies one level $K$ in
$N$ for every inducing representation at once. If there are no $K$-fixed
vectors, an $H$-fixed section vanishes on the compact subgroup and hence
everywhere. At parameter zero this gives the inclusion of the blind spaces
by linearity.
