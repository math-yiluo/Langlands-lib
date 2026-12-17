# Changing the base of a torsor patch

Let $b:T\to S$ be a scheme morphism, $G$ a group scheme on $S$, and
$U\leftarrow K\to D$ a span over $T$. The span also lies over $S$ by
composition with $b$. In `FppfTorsor.Patch.BaseChange`, `view G b i j`
is an equivalence from patches under $G_T$ on the first span to patches
under $G$ on the composite span. The schemes and underlying overlap
isomorphisms stay the same.

The construction is internal to the restriction theory of torsors.
`group_square` identifies the two comparisons of the iterated pullback of
$G$ on $K$ by projecting to $G$ and to $K$. Thus the action on each
restricted torsor changes by the same group isomorphism on $K$.
`overlapEquiv` uses this equality in both directions. The arrow condition
can be tested on the underlying scheme isomorphisms, so full faithfulness
follows on the two pieces. To lift an object up to isomorphism, lift its
two torsors by the change-of-group equivalences, transport the gluing
isomorphism to those lifts and use the inverse of `overlapEquiv`.

`restrictIso` compares pulling back a global torsor to $T$, restricting
and applying `view` with restriction to the composite span. Its components
are the two canonical pullback comparisons. Projecting to the original
torsor verifies their compatibility on the overlap. Together with
`Patch.Refinement.restrictIso` this applies when the pieces of a new
family map to the old pieces without being their fibre products. Neither
comparison assumes effective gluing.
