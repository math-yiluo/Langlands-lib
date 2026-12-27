# Restriction and support in the weighted column comparison

This is a conditional step for Arthur, *A stable trace formula I*,
§10, pp. 144–146, Proposition 10.7 and Corollary 10.8. It links
the weighted transfer columns of §7, pp. 98–100, (7.7)–(7.10), to
the ordinary coefficient of §3, pp. 45–46, (3.11)–(3.12).

## Discrete and proper terms

For the induction data of `PrincipalColumns`, `RestrictionData`
includes the embeddings, outside labels, discrete matches and ratio
matches of `OutsideRestriction`. At the target Levi the transferred
discrete column must equal the ordinary diagonal on the embedded
classes and vanish elsewhere. `EqualOnLabels` imposes the analogous
two conditions on the full column and `spectralCoefficient`.

Assume `Compatible` from `PrincipalColumns` and the identification
of the weighted Levi transfers with the outside sums. The absolute
transfer arrays imply summability of the proper terms on the enlarged
domain by summing over stable labels and then the finite datum set.
Restriction along the embedding of constituent copies gives summability
of the ordinary proper series. This argument needs no cardinality bound
on the number of inducing occurrences at a fixed target.

`comparison_iff` shows that the proper column identity at every label
is equivalent to `EqualOnLabels`. On the ordinary image one cancels
the common diagonal after applying `OutsideRestriction`. Off the image
both the discrete and the proper terms vanish.

## Principal term

If all stable row formulas hold, `comparison` gives `EqualOnLabels`.
If all but one hold, assume that the remaining weight is nonzero, that
its full columns converge absolutely and that the transfer matrix has
the finite-column right inverse in `PrincipalColumns`. Then `principal`
gives the equivalence between `EqualOnLabels` and the remaining stable
row formula. In particular, given equality on labels, the principal
stable coefficient is supported in any set containing the support of
its discrete coefficient and the labels induced from its nonzero
proper branch weights. The proof evaluates the stable proper sum at
each label outside this set, where every summand vanishes.

The inverse, the identification with the outside factors and the
discrete comparisons are hypotheses. Applying the support conclusion
to the ordinary stable domain also requires that the inducing labels
with nonzero weights induce into that domain.
