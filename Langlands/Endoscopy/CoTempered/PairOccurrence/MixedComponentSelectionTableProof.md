# Component selection using the full pair column

The [component table system, diagrams and result](../MixedComponentSelectionTable.md) use the [segment for actual occurrences](MixedSelectionTable.md) in both assertions below.

The theorem `PairOccurrence.mixedComponentSelectionTable` proves
`PairOccurrence.MixedComponentSelectionTableStatement`, the table
form of the selection in AGIKMS §7.6 for case (4c) of Lemma 7.2.3. The proof combines
the two premises of the statement, `PairOccurrence.MixedBoundedStatement` and
`MixedProjectionStatement`, with the fields of `MixedComponentSelectionTable.System`
and of `MixedComponentSelectionTable.Diagrams`. It uses no other result on
representations and follows the bookkeeping of the statement rather than a
particular passage of the source.

## The projection

`MixedProjectionStatement`, applied to the actual Jacquet operators
(`System.actual`) and to the preservation of family and parity by Levis
(`System.step`), gives two facts. A label `τ.code` of an occurrence satisfies
`keep G` exactly when its key satisfies `Within G`. Every Jacquet operator
`T.jac b d` satisfies `MixedProjection.Laws` for `keep G`. With `System.family` the
first fact identifies membership in the scope `A` with `keep G` of the label. Write
$IP$ for `cut (keep G) I`, the positive induction restricted to inputs in the family.

## The first assertion

Fix a chain $C$ in case C and a source $\sigma$ of the scope with parameter
$\varphi$ and data `PairOccurrence.MixedSelectionTable.Segment`. Apply `PairOccurrence.MixedBoundedStatement` to
the operator $IP$, the segment `Y` and its multiplicity bound `simple`, with the
actual operators, missing-block vanishing (`System.missing`) and separation
(`System.sep`). Two of its hypotheses mention the operator, and both pass from $I$ to
$IP$:

- In the induction models `PairOccurrence.MixedBounded.Models` only the field `column` involves the
  operator. Its input is an occurrence of the scope, so its label satisfies `keep G`.
  `Laws.inside` then gives $IP$ equal to $I$ on that input, and the column of the
  given model is a column for $IP$. The occurrence in the full pair induction
  is passed through unchanged, since the pair operator stays fixed.
- For each higher length $e$ with $d < e \le t$ and $e \equiv d \pmod 2$ the cuspidal
  derivative is kept. The commutation of $I$ with `T.jac C.ρ e` gives that of $IP$ by
  `Laws.commutes`.

The conclusion is that every occurrence is outside the Jacquet run of $\rho$, and that
there is a tail family `MixedTail.FamilyData` for $IP$ with scope `A` and a higher
string `MixedString.FamilyData` on it. The tail proves the first assertion.

## The second assertion

The original source is `D.swap.occ`. It lies in the scope by `D.start` and has the
parameter of the chain by `D.swap.param`, so the first step supplies the fields
`outside`, `tail`, `sameScope` and `higher` of `MixedComponentSelectionTable.Result`.
The remaining fields are proved as follows.

- `standard`: the base key `z` satisfies `Within G` by `D.base`, so the label of every
  occurrence of the fiber `D.fiber` satisfies `keep G`. `Laws.inside` turns the
  agreement `D.standard` for $I$ into the agreement for $IP$.
- `factors`: `MixedTableScope.Reads.factors` of `System.reads`, applied to this
  agreement.
- `inverse`: `D.source` rewrites the inverse permutation on the summand of
  `(B.P y).group` by the duality of `D.swap` on that summand. The groups of `y` and
  `x` are equal since their indices are equal (`B.group_eq` and `D.same`) and the
  index is injective (`B.unique`). The second components agree by `D.duality`.
- `covers`: let `τ` be an occurrence of the scope whose block labels are those of the
  mixed replacement. Its key and `z` satisfy `Within G` by `System.family` and
  `D.base`, so they lie in the same family; this is the private lemma
  `family_of_within`, a case check on the index. Both keys are tempered and good, and
  their block multisets agree by `D.blocks`, so `System.keys` shows that the key of
  `τ` is `z`. After substitution `τ` is the occurrence of `D.fiber` at its own
  index. No occurrence in the base packet is chosen beforehand.
- `tempered`: `LocalGroup.componentTempered_iff_modCenter` turns component
  temperedness (`System.tempered`) into temperedness modulo the center on a group
  whose identity component is not an abelian subgroup of index two. On the group of
  `y` this is `D.ordinary`. If the standard degree exceeds two it follows from
  `System.binary`, which bounds the degree by two in the abelian index-two case.
- `mem`: the identification of the scope with `keep G` above.
- `support`: by `Laws.support`, a nonzero value of $IP$ on an input forces the
  input to satisfy `keep G`, hence to lie in the scope.
- `laws`: the laws of the projection for the operators `T.jac C.ρ e`.
