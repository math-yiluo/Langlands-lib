# Proof of compact control by orbit polynomials

`OrbitPolynomial.support` proves `SupportStatement`. Only the
nonarchimedean matching equivalence uses `Transfer.MatchingStatement`.

## Specialization on the norm correspondence

Choose a pair of rational points witnessing membership in the fibre
and a common geometric torus representative $t$ as in `NormData.Related`.
The source identity identifies the polynomial of each coordinate after
extension of scalars with the orbit polynomial evaluated at $\xi(t)$.
The latter is monic. Injectivity of the field extension gives monicity
over the original field, and the two maps preserve the degree of a
monic polynomial. By the target identity the coordinate is the value of
the distinguished orbit element at $\xi(t)$. Evaluation of the orbit
polynomial at this element gives zero. Mapping that equality to the
algebraic closure and using injectivity again proves the root equation
over the ground field.

For each source parameter, the target coordinates therefore lie in a
finite product of finite root sets. The coordinate embedding is injective,
so the fibre is finite. For the compact bound, take one plus the sum of the
norms of the coefficients below the degree of the orbit polynomial. This
function is continuous on the source parameter space, even at parameters
with empty fibres, since the number of terms is fixed. It is bounded on
the given compact set. The lemma `norm_root_le_one_add_sum` bounds each
coordinate by the corresponding bound. Pull the resulting compact box of
closed balls back by the closed embedding of the target parameter space.

## Localization

For a nonarchimedean source test, `OrbitParameter.support` gives a compact
set of source parameters containing those of every nonzero orbital
evaluation. Use the compatible local field norm to apply the compact bound
above. If a target parameter lies outside the resulting compact set,
every matching source orbital evaluation vanishes. The matching row is
then zero by `LocalMatching.row_zero`.

Convert each germ to an open neighborhood on which a single auxiliary
test realizes the required rows. The lemma `glueEvaluations` uses the
compact support bound and the stable parameter's clopen cutoffs to
obtain one test on all rows. The normalized equation of
`MatchingStatement` gives matching. Conversely a match restricts to a
germ at every parameter.

At an archimedean place, membership in the matching locus includes the
norm relation. The compact bound applied to the two parameter maps
therefore gives `Localization.CompactOver` directly.
