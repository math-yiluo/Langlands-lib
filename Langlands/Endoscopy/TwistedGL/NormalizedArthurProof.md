# The normalized twisted GL operator equals Arthur's descent

`normalizedArthur` proves `NormalizedArthurStatement` in the ordered string
model of AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, Theorem 1.9.1 (p. 28) and §§3.3–3.4. The matching hypothesis
is a single twisted match on a family of irreducible unitarizable row
quotients.

The proof applies [`normalizedArthur_of_inputs`](NormalizedArthurReduction.md).
The Jacquet families from `jacquetExistence` and the block Whittaker equation
`twistedWhittaker` give the tempered comparison via `temperedFromJacquet`.
The Jacquet families use the representation universe `max u v` of the weight
blocks. All three universes `u`, `v` and `z` remain independent.

`recoverRowMatch` recovers the match of strings and supplies the finer block
equivalences for the matched row images. With the tempered comparison,
`arthurComparison` supplies the projection and the operator diagram.
`rowNormalization` chooses finer block maps normalized in both orders whose
row descent gives normalized outer maps $b_0$.

For any independently normalized outer maps $b$,
`leviQuotientNormalization` identifies their lower twisted value predicate
with that for $b_0$. This transfers existence, uniqueness and the operator
comparison to $b$. For every Whittaker twist $T$ on the standard module $I$,
the resulting operator $V$ on the induction $Y$ of the row images satisfies
$V r = r T$ for every $G$-map $r\colon I \to Y$ and equals every Arthur
descent of $T$.
