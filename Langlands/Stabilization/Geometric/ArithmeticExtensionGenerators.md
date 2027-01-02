# Lifting the outer action in an arithmetic extension list

`Enumeration.HasWeights` is the normalization of the coefficients of
an aggregate unramified Levi system by the values of `iLevi` on the
actual ambient data of the enumeration and the fixed Levi datum. The
construction uses this as a hypothesis, as in the weight field of
`PrincipalModel`.

`translate` transports the action on extension marks through `lookup`.
`moved_iff` identifies the endpoint of the move of a mark with the
unique translated index. For `weight_of_move`, the dual conjugation in
`ExtensionMark.order_move` preserves the barred centre order of the
ambient datum. Both extensions are elliptic by incidence, so the two
values of `iLevi` agree.

`outerGenerators` takes the set of quotient representatives of all
nonidentity outer elements. Its image generates the outer group since
the identity already belongs to the generated subgroup. When the outer
group is finite this gives a finite set of lifts. `outer_transport_iff`
reduces the arithmetic transport condition to comparing each index to
its translate for each nonidentity element. This includes an index
fixed by such an element. For a trivial outer group there are no such
comparisons.

In a normalized Weyl comparison, `representativeWeights` evaluates
`Actions.coefficient` at the index corresponding to the selected mark
of each orbit. The centre identifications of `Normalization` convert
the resulting ratio to that on the two global lists.
`references_of_factors` applies these weights and generators to the
projected transfer factors of `VisibleProductRows`. It uses a single
bijection of ordinary classes for the given Levi orbit, with the
ordinary orbital comparison. It also requires full transport of tests,
a label giving the individual factors at each visible index, arithmetic
matching of the translated entries and the flag comparisons at the
representatives. Under these hypotheses `references_of_full` gives the
reference rows.
