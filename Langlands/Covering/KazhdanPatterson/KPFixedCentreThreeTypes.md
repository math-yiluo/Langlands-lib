# Three distinct types in the absence of a simultaneous lift

`HasKPTypeComparison` packages a product identity for a family of local representations and a tuple of targets indexed by a finite set of places. The identity has a common nonzero scalar for the covering terms. The tests at $a$ and $b$ have nonzero ordinary trace. At $a$ only the target type can have nonzero covered trace. At $b$ the specified covered test detects its target. Assume finite support for fixed lists with these two tests and trace realization everywhere else.

Assume all models are irreducible and admissible. The lemma `select` applies fixed-level selection at all free places. This gives a member matching everywhere except possibly $b$, with nonzero trace at $b$. The first auxiliary condition ensures a match at $a$.

Now use $w$ as the second auxiliary place. In `variation`, a member matching at $a,w$ and differing somewhere else has nonzero trace at both auxiliary tests. At $w$ this follows by equivalence to the target. At $a$ some member contributes by selection, and its model is equivalent to that same first target. Thus the cancellation lemma supplies another member with identical types outside $w$ and a trace ratio at $w$ with strictly negative real part. Its type at $w$ differs from the target.

`HasKPTypeComparison.alternative` uses the two comparisons on a common family for distinct $a,b,w$. In the absence of a member matching everywhere, `HasKPThreeTypes` records the following three members.

| Member | At $b$ | At $w$ | Elsewhere in the selected set |
| --- | --- | --- | --- |
| $i$ | differs | matches | matches |
| $j$ | matches | differs | matches |
| $k$ | same type as $i$ | differs | matches |

The first two come from selection. Apply `variation` to $i$ with second place $w$ to obtain $k$ and the negative real part of its trace ratio to $i$ at $w$. The table distinguishes three tuples even when indices include repeated copies. The result is conditional on the two comparisons and allows this second alternative.
