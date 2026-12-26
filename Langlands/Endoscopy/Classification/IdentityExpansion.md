# Finite length and unitarity from identity-component characters

The identity-component restriction arises in comparing packet sums at the
Arthur element in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining
relations and co-tempered A-packets*, arXiv:2410.13504v3, §§1.6 and 1.10.
The following criterion is derived from `Character.finiteExpansion_iff`
and `LocalGroup.unitary_of_sum_mem` for use with that comparison.

For a local group $H$ let $A_i$ be a finite family of smooth admissible
complex representations and $\pi_j$ a finite family of irreducible
admissible classes. The families may have unequal sizes and repetitions.
`LocalGroup.IdentityExpansion` asks for

$$
\sum_i \operatorname{tr} A_i(f) = \sum_j \Theta_{\pi_j}(f)
$$

for every Schwartz–Bruhat test on the full group supported on the designated
identity subgroup. The same Haar measure is used throughout. Both conclusions
below require that subgroup to have index one or two.

## Finite length

`IdentityExpansion.length` proves that every $A_i$ has finite length. Take
the sign character $\chi$ of the quotient, trivial in index one. For any
full-group test $f$, the test $f+\chi f$ vanishes off the subgroup. Its
trace is the sum of the traces on $f$ of a representation and its twist
by $\chi$. Thus adjoining the twists to both families gives equality on
all tests and preserves admissibility and irreducibility where required.

The proof reindexes the enlarged families by finite ordinals and forms the
smooth direct sum on the left. Its fixed vectors inject by projection into
the finite product of the fixed spaces of the summands, proving admissibility.
The coordinate inclusions and projections give the trace sum by
`Summands.trace_scalar`. The full character now has a finite expansion into
irreducibles, so the finite expansion criterion gives finite length. The
injection of each original summand passes this property to it.

## Unitarity

`IdentityExpansion.unitary` assumes in addition that each $A_i$ is
unitarizable and proves unitarity of every $\pi_j$. Finite length supplies
finite generation over the group algebra. `constituents_of_unitary` then
splits each $A_i$ into finitely many irreducible summands. Each inherits
an invariant positive form by its inclusion. The trace equality therefore
places the sum on the right in the span of restricted unitarizable
irreducible characters. The identity-component unitarity criterion applies
to this unsigned sum. No matching between individual labels and summands
is required or concluded.
