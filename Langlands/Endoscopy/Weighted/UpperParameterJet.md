# Congruence of two parameters over the upper field

`RegularParameter.SameJet` compares two rational regular parameters over
a single local field. It uses the extended additive valuation there to
test all Levi invariant polynomials over a specified coefficient field
in the separable closure. As in the comparison across two fields, the
test is independent of the choice of toral representatives.

Let $P$ be an unramified stage with an identification $j$ of separable
closures. `valuation_ge_nat_iff` shows that an element of the lower
closure has valuation at least $n$ if and only if its image has upper
valuation at least $n$. The proof compares the element with the $n$th
power of a lower uniformizer. The order of that power is $n$ over both
fields by `UnramifiedStage.ord`, and the closure identification preserves
the ordering of valuations.

When $j$ respects the coefficient field, polynomial evaluation commutes
with $j$ by testing the character generators. Consequently `jet_iff`
relates the lower test on $X,j^{-1}Y$ to the upper test on $jX,Y$.
When the stage degree is one modulo the order of the splitting quotient,
`parameterJet_iff` identifies `ParameterJet` between a lower parameter
and an upper parameter with `SameJet` between the scalar extension of
the former and the latter.

In particular, `existsUnique_match_of_sameJet` starts with any finite
coefficient field in the upper closure and transports its embedding back
by $j^{-1}$. For integral parameters and invertible ambient Weyl order,
agreement upstairs at depth $|W_S|^2 n$ therefore gives a unique upper
representative matching the chosen lower representative at depth $n$,
provided $n$ strictly exceeds its root valuations. This is the estimate
of `ParameterJet.existsUnique_match` with all congruence tests made in
the upper field. The estimate allows different finite coefficient fields
at different stages.
