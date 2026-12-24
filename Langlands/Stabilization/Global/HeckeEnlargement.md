# Independence of the excluded places

`HeckeStage.enlarge` replaces the initial finite set \(V\) by a finite
superset \(T\). It retains the group, test space, stable evaluations and
local factors. `HeckeDiscrete.enlarge` restricts the discrete system to
levels containing \(T\), copying the joint data at each such level.
In particular the archimedean norms, pairs and Satake families there
are unchanged. `CommonNorms` and `Full` pass to this restriction.

If \(T\) contains `D.exceptionalPlaces`, `characters_enlarge` gives the
joint characters throughout the restricted system by `D.characters`.
Consequently `partition_enlarge` applies `HeckePartitionStatement`,
assumed as a hypothesis, with common norms and fullness on the retained
levels. The argument needs no characters at discarded levels.

The global parts at a radius and image class are defined by existence
of a level and a pair. Increasing the initial set can only shrink them.
For two nested initial sets giving complete partitions, take a part
indexed by \((t,c)\) in the first partition. Exhaustiveness of the
second puts it in a fibre indexed by \((t',c')\). That fibre lies in
the first partition's fibre with the same index. Disjointness in the
first partition forces equality of the indices. This proves
`parts_enlarge_eq`.

`independent_enlargements` compares two sufficiently large initial
sets through their union. It uses `HeckePartitionStatement`, common
norms, and fullness on both retained systems. The two sets of isotypic
parts agree for every radius and image class. Since `IsTrace` uses
only the space spanned by those parts and the unchanged integrated
action, the trace conditions agree for every linear form. This proves
independence of the condition without assuming that a trace exists.
