# Restoring the diagonal in the general coefficient

Arthur, *A stable trace formula I*, pp. 45, 100, 113 and 144–146,
compares the ordinary formula (3.12) with (8.14)–(8.15) and the
proper sums (10.21)–(10.22). `InducingSum` gives a pointwise
calculation for the implication in Corollary 10.8.

For a fixed local class \(\pi\), `proper` takes the complement of
the diagonal in `InducingFamilies.Occurrence`. An occurrence keeps
its Levi, discrete inducing class, twist and constituent copy. Its
outside labels belong to `GlobalLabels.Fibre`. The summand uses the
adelic discrete coefficient, the ratio evaluated at the given twist
and the Weyl weight. In particular `proper_row` agrees by definition
with the corresponding rows of `spectralCoefficient`.

`diagonal_hasSum` computes the other rows. A diagonal occurrence
forces \(\pi\) to be discrete by the diagonal constituent identity.
For a discrete \(\pi\), `occurrence_eq_diagonal` gives uniqueness and
the two self weight identities give `GlobalLabels.discrete`.
Otherwise the diagonal is empty. `recover` adds the two complementary
sums. It allows a discrete class to occur in a proper induced
representation as well.

`Inclusion` embeds the occurrences and each outside fibre into larger
sets, preserving the Weyl weights and outside factors. `Discrete`
expresses equality of the discrete coefficients on the images and
vanishing on the extra labels. `Inclusion.hasSum_term` transports
each outside sum, and `Inclusion.hasSum_row` then transports the
sum over occurrences. `DiagonalMatch` performs the analogous
comparison at the ambient Levi. These encode the discrete input in
part (a) of Global Theorem 2 after identifying the labels.

`compare` uses these comparisons and a `HasSum` version of (10.21)
in occurrence order to recover the ordinary coefficient.
`zero_of_not_mem` gives vanishing off the ordinary spectrum. For
part (b), `stable_support` uses only the vanishing branch of (10.22).
If the local label lies outside the ordinary set then every adelic
lift does too, so each discrete summand in (8.15) vanishes.

This is a conditional comparison. The identifications with the
enlarged spectral sets, the discrete input and the expansions in
Proposition 10.7 are hypotheses. The equalities of inner `tsum`
values do not supply convergence of the outside sums.
