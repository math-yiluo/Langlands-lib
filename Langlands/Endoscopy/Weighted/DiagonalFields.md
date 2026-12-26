# Fraction fields for the diagonal pencil

Let $P$ be a diagonal pencil over finite fields $k\subset K$, with nonzero
covering degree $n$, and fix a chart $s$. Write $B$ for `P.rationalPatch s`
and $A$ for the subalgebra `P.deckFixed s` of deck invariants.
`DiagonalPencil.FunctionFields` packages fraction fields $F$ of $A$ and $E$
of $B$ with compatible maps into a single separable closure of $F$.
The compatibility includes both ways of mapping the constants into that
closure, through $F$ and through the cover chart.

`functionFields` realizes these choices with the two fraction rings. For
arbitrary such fields, the injection $A\to B\to E$ extends to $F\to E$
by `IsFractionRing.lift`. The algebra map identity for this lift gives the
first tower. The finite Galois extension described in `DiagonalFunctionField`
embeds over $F$ into its separable closure by `IsSepClosed.lift`. Compose the
maps to obtain the chart and constant algebra structures there. Commutativity
of the embedding over $F$ and the first tower identify the two constant maps.
For any such choices the closure is also Galois over $E$ by passage to the
upper extension of the Galois tower.

For the chart at `true`, `lift_over_functionFields` applies
`genericLift_nonempty` from `DiagonalToralLift` with these structures.
Given a diagonal model, a jet, sections satisfying its conditions, and the
ambient Weyl order invertible in the constant field, a generic regular lift
therefore exists over this separable closure. The construction supplies the
fields independently of the jet and the sections.
