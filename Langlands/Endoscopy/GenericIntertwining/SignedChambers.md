# Opposite factors and additivity on signed classical chambers

This module gives finite weight calculations for the normalizing factors
in AGIKMS v3, §§1.7 and 2.3, in the conventions of `ClassicalWeightData`.
They are used to distinguish two operations. A decomposition of the
inversions factors a forward normalizer. Pairing with a reverse step
instead gives a product of opposite factors, relevant to the same-Levi
normalization of Arthur (2013), §2.3, (2.3.8)–(2.3.9).

`ArthurNormalization.SignedChamber` requires the nilradical weights to be
those of a standard Levi, either directly or after conjugation by a group
element with a specified signed matrix and relative Levi action. For a
faithful frame, every nonzero restriction of an absolute coroot then
appears with exactly one sign. Indeed the absolute coroot or its negative
is positive, and positivity of evaluation at the standard level makes the
two possible restricted signs disjoint. Signed transport commutes with
restriction and preserves nonzero weights. The module also proves that
every nilradical weight is such a nonzero restriction by evaluating at a
witness of positivity.

For a classical `WeylWeights` frame, `pullback_chamber` uses the given
lift itself as conjugating element. The source chamber is available by
the first alternative when the source Levi is standard. Other parabolics
require their own chamber data. `opposite_of_signed` proves the negation
bijection between the two separating sets. `paired_product` therefore
writes the product of the reverse and forward normalizers over just the
forward separating weights. The weight $-\beta$ uses the negative of the
exponent for $\beta$.

For three signed chambers assume that each weight positive at both ends
is positive in the middle. Applying the same hypothesis to its negative
also excludes a weight positive only in the middle. The losses in the
two steps are thus disjoint and exhaust the losses between the endpoints.
`normalizer_between` applies this partition to the actual rank-one factors
using the frame's `WeightPartition`. These finite product equalities need
no nonvanishing hypotheses. They do not prove an operator composition law
or a Plancherel comparison.
