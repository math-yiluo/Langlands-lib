# Selection on a projected Jacquet table for full pair occurrences

The [selection statement](MixedSelectionTable.md) uses the [bounded comparison](MixedBounded.md) at actual full pair occurrences.

`PairOccurrence.mixedSelectionTable` proves `PairOccurrence.MixedSelectionTableStatement` from its two hypotheses `PairOccurrence.MixedBoundedStatement` and `MixedProjectionStatement`. Write $P$ for the coordinate projection retaining the fibers of `keep G` and $IP$ for `cut (keep G) I`, the operator on which both conclusions are stated.

From `System.actual` and `System.step`, `MixedProjectionStatement` gives two facts: on the label of a tempered occurrence, `keep G` agrees with the test `Within G` on its key, and every Jacquet operator of the table satisfies `MixedProjection.Laws`. Combined with `System.family`, membership in the scope $A$ is the condition `keep G` on the label.

## The bounded calculation on a source

Let $σ$ be an occurrence in $A$ with parameter $φ$, for a chain in case (4c) with a `Segment` for the full operator $I$. The proof applies `PairOccurrence.MixedBoundedStatement` to $IP$. It uses the same bounded segment and multiplicity bound from `Segment`, together with the actual operators, vanishing at missing blocks and separation from `System`. The occurrence of the two-copy member in the full induction from the stripped member is retained since the pair operator is unchanged. Its model hypotheses for $IP$ are those of `Segment.models` with only the column field changed. The input of a column is an element of the restricted spectrum, so it lies in $A$ and is retained, and `Laws.inside` shows that $IP$ and $I$ agree on it. At each higher length the cuspidal derivative is unchanged, and `Laws.commutes` turns commutation with $I$ into commutation with $IP$.

The bounded calculation returns Jacquet vanishing `Outside` at all missing blocks. It also returns a `MixedTail.FamilyData` for $IP$ with scope $A$ and the corresponding `MixedString.FamilyData`. The first conjunct of the statement keeps only the tail data.

## The result on the original source

For `Diagrams` $D$, the source `D.swap.occ` lies in $A$ by `System.family` and `D.start`, and its parameter is that of the chain by `D.swap.param`. The bounded calculation at this source gives the fields `tail`, `higher`, `sameScope` and `outside`. The field `laws` is the family of projection laws at the chain's block. The other fields are obtained as follows.

- `standard`: the tempered base key $z$ is retained by `D.base`, so `Laws.inside` shows that $IP$ and $I$ agree at each occurrence of its fiber. Then `D.standard` transfers to $IP$.
- `factors`: `Reads.factors`, from `System.reads`, is applied to this agreement.
- `tempered`: this is `System.tempered`.
- `mem`: the scope is $A$, and membership in $A$ is `keep G`.
- `support`: by `Laws.support` a nonzero column of $IP$ has a retained input, which therefore lies in $A$.
- `inverse`: after rewriting with `D.source`, the two sides are elements of the disjoint union of irreducibles over the groups. Their groups agree because `D.same` identifies the indices of $y$ and $x$, and a group of the table is determined by its index (`B.group_eq` and `B.unique`). Their components agree by `D.duality`.
- `covers`: no occurrence in the base packet is given in advance. Let $τ$ be an occurrence in the scope whose parameter is the block multiset of the mixed replacement. Its key group and the group of $z$ are both `Within G`, by `System.family` and `D.base`. The private lemma `family_of_within` then puts them in the same family. By `D.blocks` the two keys have the same label multiset. Both keys are tempered and have no bad part, so `System.keys` shows that the key of $τ$ is $z$. After substitution, $τ$ is the occurrence of `D.fiber` at its own index.
