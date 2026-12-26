# Projecting ambient roots onto indivisible restrictions

To group the absolute normalizer factors of Mœglin–Waldspurger
I.6.3(13) one needs the indivisible restriction of each ambient root,
with its sign. The construction here uses the based twist in the
ambient root datum.

`column` sums the Cartan entries in one column over the fibre of its
restriction. By `DiagramAdjacentPair` this is a positive integer and
only the diagonal can contribute positively, so the sum is at most 2.
If both $r$ and $2r$ occur, the two fibres have equal root sums by
`DiagramDoubleFibre`. A coroot over $2r$ splits as the sum of two
coroots over $r$. Pairing with the common root sum shows that the
column value for $2r$ is twice the value for $r$. Thus `double_column`
gives 1 at $r$ and 2 at $2r$. In particular $r$ has no half-root.

`Over` relates an ambient root to an indivisible restriction when its
restriction is that functional or twice that functional. The preceding
calculation gives existence. Uniqueness follows from indivisibility and
cancellation of 2 on integer functionals. `primitiveRestriction` is
the resulting surjective map to `DiagramRootSymmetry.Roots`. The lemma
`primitive_eq` characterizes all its fibres.
