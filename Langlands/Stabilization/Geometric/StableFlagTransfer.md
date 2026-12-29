# Detecting the ambient Levi transfer at a flag

The bounded labels of Arthur, *A stable trace formula I*, §8, pp. 104–105,
are attached to distributions. The weighted identity (8.2) instead compares
scalar values. The following two deductions distinguish the information
needed from each comparison in the flag calculation of Lemma 10.2.

Fix a singleton arithmetic model `J` for a group and its Levi datum, an
added label `l`, and a flag compared by `FlagRow` to the entry at extension
`e`. Suppose its stable integral is nonzero. The goal is a nonzero vector
of transfer factors for `l` on bounded classes of the original Levi.

## A measured image

`vector_ne_of_image` assumes a `MeasuredImage` exists when the datum is
unramified at the new place. It specifies an added index in an enlargement
of the Levi, a bijection on bounded classes and the measured distribution
comparison on spanning finite Hecke tests. A nonzero flag forces this
unramifiedness by `unramified_of_flag`. Under the raw family, membership
and conjugacy measure hypotheses, `MeasuredTransfer.factor` now identifies
the factors. A zero vector would make the transfer row of the index zero.
By the transfer law its orbital distribution would vanish. This contradicts
`OrdinaryProducts.stable_ne_zero`, applied using coverage and a single
original extended basis label. The argument allows cancellation among
extensions. Existence of the measured image is a separate relevance and
basis comparison hypothesis.

## A common value across extensions

`vector_ne_of_matched` uses `MatchedExtensions` instead. For every extension
with `OrdinarySupport` one must match its recursion to that at `e` and
verify that the real part of its coefficient is positive. The support set
contains `e`. All extensions outside it have zero stable value. On the set,
`Matching.stable` identifies all the values. Thus (8.2) for the singleton
model gives the transferred weighted integral as the product of the
nonzero stable value and a sum with positive real part. A nonzero ordinary
term in (8.1) then supplies a nonzero vector coordinate. Without such
control, different contributions to (8.2) could cancel.

## Matching at the added places

`RealizedTransfer.Level.InsertedComparison` specifies an embedding of the
model classes into bounded source classes and equality of distributions
on generators of `insertedPairs` for the auxiliary index under consideration.
`inserted` extends the equality by linearity and writes it as a finite sum
on the source. `exists_row` uses either nonvanishing result above and
injectivity of the class embedding to give a nonzero finite row with this
identity on all inserted pairs. Neither argument needs the unweighted
orbital integral of the auxiliary unit to be nonzero.
