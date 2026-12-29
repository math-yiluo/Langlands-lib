# Trace comparison through reduced presentations

For a non-tempered key $x$, call a positive presentation reduced here if its residual parameter has no repeated self-dual block. Non-self-dual pairs may remain. `ReductionOperators` collects operator hypotheses for three changes of presentation.

* At a single inner GL factor, take the inner action laws, a stage equivalence and its inner and outer operator compatibilities as in `JoinedTrace`.
* When a retained split plane is absorbed into a presentation with zero residual degree, take triviality of bad flips there and an occurrence resolution with the two `PlaneOperators` identities.
* When the residual key is unchanged at a reduced presentation and a permutation matches GL labels, take equivalences of the induced models on corresponding occurrences intertwining the individual flips, as in `ReorderedOperators`.

Also assume `BlockSwaps` at each positive presentation. This formulation of the operator inputs needs no comparison directly between two differently retained planes.

`ReductionOperators.reduce` uses the catalog hypotheses `RefinementRange`, the action laws at $x$ and ALIR at strictly smaller keys. It constructs a reduced presentation with `TraceLift` in both directions. For a repeated self-dual residual label, `PairRemoval.single_or_plane` gives two possibilities. A single removal allows use of `TraceLift.join` and `TraceLift.split`, followed by recursion on the strictly smaller residual degree. Here the positive length of the outer presentation ensures that the ALIR input used for the split into occurrences is at smaller degree than $x$. In the exceptional split plane, non-temperedness of $x$ allows `absorb_plane` to arrange the list so that the innermost GL factor has dimension greater than one. `PlaneOperators.lifts` gives both lifts, and zero residual degree gives the required absence of repeated blocks.

`ReductionOperators.lift` applies this construction to two positive presentations. The GL multisets of their reductions agree by `TerminalList.unique`. Semisimple rigidity in `reordered` identifies their residual keys and supplies a matching of positions. `Reordering.generators` and `TraceLift.of_generators` give the middle lift. Composing the three lifts matches each source word with a target word in the same component class with equal trace on every test. This is an internal reduction of the multiple-presentation comparison, conditional on the operator and parameter hypotheses above.
