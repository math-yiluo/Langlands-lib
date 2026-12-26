# Regrouping the proper contribution

`Langlands.Stabilization.Geometric.properExpansion` proves
`ProperExpansionStatement`. The rearrangement is the proper part of the
calculation in James Arthur, *A stable trace formula I. General
expansions*, §7, pp. 95–97, using the support principle of §2, p. 32.

Fix a bounded set. For each proper datum, take the bounded auxiliary set
given by `BoundedPreimages`. The lower support hypothesis gives only
finitely many nonzero stable indices over this set. Their images contain
all the contributing parts meeting the original bound for this datum.
The union over the finite set of data is finite. A nonzero weighted
distribution on a part requires a nonzero input on its fibre, so this
argument also bounds the support after summation.

For any auxiliary test, the support assertion of `localization` for the
auxiliary basis kills each term whose locus misses the test support. By
`LowerDiscrete`, applied to the bounded set given by the support of that
test, only finitely many of the remaining terms are nonzero, so the lower
sum is finite. Linearity follows by distributing the sum over a linear
combination. Every stable index annihilates the stably null tests by the
definition of the stable subset, hence the sum has this property.

Now fix matching tests. A finite outer sum of finitely supported sums is
the sum over the dependent pairs of datum and stable index, by summing over
the dependent union of their supports. On the original group, retain the
finite set of contributing parts meeting the test support and, over each,
the finite support of the lower coefficients on its fibre. Forgetting the
part and the image index injects this dependent union into the set of
auxiliary pairs because transfer has at most one image. It covers every
nonzero summand on the auxiliary side. Indeed a missing image gives zero
on matching tests, and a nonzero image evaluation forces the corresponding
locus to meet the original support. Expanding the weighted linear
combination and applying the matching law on each retained index now
identifies the two finite sums.
