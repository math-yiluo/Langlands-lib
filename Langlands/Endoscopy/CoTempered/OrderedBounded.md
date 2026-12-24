# Ordered charts on the bounded packet table

`OrderedBoundedStatement` is an internal reduction for applying the
AGIKMS §6.5 comparison to the bounded family in
`StarComponentApplicationStatement`. It gives `OrderedSwap.ChartData`
with both label universes equal to the packet index universe. The field
and the group have the same universe, and the models are those of
`PacketTable.Operators` over the common field. The bounded table, family
and field are the restrictions of the given objects to degree at most
`G.degree`.

The hypotheses on the original system are `PacketInput`,
`ComponentTemperedInput`, the table pairings, the trivial endpoint and
tempered even action. They also include the row models, common twists,
Weil choices and the results listed in `OrderedBounded.Lemmas`.

On the restricted table `OrderedBounded.Data` specifies duality, an
ordinary catalog when applicable, ordered cut geometry and common
weighted triples. For the co-tempered rows in the induction range it
requires an operator realization at each presentation and comparisons
on the assigned residual labels with presentations having swapped
blocks. In the one-block case it further requires a realization for the
original presentation. The hypotheses retain the twisted Levi identities
inside those realizations.

The degree bound also includes groups of the same degree as `G` other
than `G` itself. For these extra rows `Needed` asks for the parabolic
inputs only in the even orthogonal case away from the split zero endpoint,
and only for zero blocks. This makes the identity parabolic available for
the terminal determinant comparison on every required row. No separate
hypothesis of terminal determinant pairs is used.
