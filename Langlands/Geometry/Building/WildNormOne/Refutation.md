# Negation of the scaled comparison in unramified lifts

`RefutationStatement` is exactly the negation of
`Langlands.Geometry.Building.TameLiftedGroupsStatement.{0}`. It uses the
original universal proposition with its action, embedding, apartment,
order and scalar-tower hypotheses intact.

This formulation isolates the logical consequence of the wild norm-one
example in `notes/errata/kaletha-prasad-2023-bruhat-tits-new-approach.md`.
A witness with the data in `HasLiftFailure` gives, at $r=1/3$, a point in
the preimage of the transported upper subgroup and outside the lower one.
The first conjunct of the universal conclusion would equate the two
subgroups. The example needs no failure of the second conjunct, which
concerns Galois stability.

The scope is the intrinsic upper group at depth $er$ in the Library
formulation of Kaletha–Prasad, *Bruhat–Tits Theory* (2023), Proposition
12.9.4, pp. 464–465. A subgroup of a Weil restriction computed at $r$ over
the lower field gives a separate comparison. The distinction is explained
in `Counterexample`.
