# Extension of twisted cameral evaluation by schematic density

`Langlands.Ngo.Hitchin.lineTorusEvaluation` proves
`Langlands.Ngo.Hitchin.LineTorusEvaluationStatement`. This supplies the
evaluation in all frames used in the map to fixed points associated to
Ngô, *Le lemme fondamental pour les algèbres de Lie*, Corollary 4.8.1,
p. 68. See [LineTorusEvaluation](LineTorusEvaluation.md) for its relation
to the cocharacter comparison of §5.5.

## Extending character values

Write $S$ for the curve family and $R$ for its regular open. The inclusion
of $R$ is quasi-compact and scheme-theoretically dominant. Both properties
survive a flat base change $V\to S$. The map on sections of the structure
sheaf is therefore injective. By `pointsEquiv`, two maps over $S$ from
$V$ to the diagonalizable group with character group $M$ agree as soon
as they agree over $R$. This is `dense_ext`.

In `extend`, apply this argument on intersections of opens of $V$ to glue
local extensions of a natural assignment of values over $R$. The glued map
has the prescribed value on every regular test by pulling the cover back
to that test and using naturality.

## Universal tests

Let $Y$ be the split cameral cover, and $G=J_a$ the specialized group.
A frame on a test over $S$ determines a point of $Y$ by `splitPoint`.
Together with a group point this gives a map to $Y\times_S G$, natural
in the test. The tautological frame and point pull back to the original
pair. This product is flat over $S$ by flatness of the toral cover and
of the group, and étaleness of the outer cover.

`global` applies `extend` to the tautological pair. Pullback of the
resulting map gives an evaluation on every test. `eval_exists` checks
multiplicativity first on flat tests by restricting to $R$, where it
holds for the given chart. The flat test $Y\times_S G\times_S G$
then gives it for an arbitrary frame and two points by pullback. A
parallel argument with individual units (`same_units`) on $Y\times_S G$
gives uniqueness and the deck transformation formula. These arguments
do not require the inverse image of $R$ to be dense in arbitrary tests.

## Local input for the line twist

`line_values` chooses an open cover trivializing the line bundle. On
each open, read both the lift and the group point in the chosen frame
and apply the original cameral evaluation. This is defined at ramified
lifts too. The calculation `framed_nat` transports it with the *same*
line frame restricted to a further test. On a regular test the local
formula `IsLineTwist` identifies it with the regular chart. This suffices
for gluing by the preceding density argument.

`pull_values` projects both coordinates of the frame along the change
of base. `specialize` uses the base change adjunction on group points
and interprets the local character values as maps to the diagonalizable
group. These supply the local extensions required by `assemble`.

## Assembly

`lineTorusEvaluation` composes these steps: `line_values` gives local
values for the line twist `H₀`, `pull_values` carries them along `q`,
`specialize` turns them into local extensions over the family of the
parameter `a`, and `assemble` combines `eval_exists`, `uniqueness` and
`deck` into the unique evaluation that extends the pulled back chart and
respects the deck action.
