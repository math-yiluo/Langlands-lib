# Constructing the table at a selected summand

The theorem `mixedTableModel` proves `MixedTableModelStatement`
(Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, §7.6): from the data
`MixedTableModel.Data` it constructs `MixedBranch.FamilyTable` at the summand
selected on the smaller packet. Besides the statement module it uses the proved
theorems `mixedAction`, `mixedHead`, `mixedRealization`, `mixedAubert`,
`finiteActionOrder` and `actsOfALIR`, and the two hypotheses of the statement,
the top comparison statement and the replacement statement.

## Inverse identities

`mixedTableModel` inverts both forward permutation identities. At residual rank
the selection already identifies the inverse permutation with the dual
comparison: `I.inverse` and the residual identity of the data give `inv₀`. At
ambient rank apply the inverse at the chosen label to identify the two group
indices, then use the assigned duality on every class. This gives both inverse
identities and the ambient reading on the disjoint union of classes (`inv` and
`read`).

## The enlarged occurrence and its parameter

Injectivity of the residual comparison identifies the image of the selected
label with the residual quotient. The mixed action theorem `mixedAction`,
applied with `mixedHead`, `mixedRealization`, `mixedAubert`,
`finiteActionOrder` and `actsOfALIR`, gives an inner summand over the selected
tempered label (the private lemma `occurrence`). Its matched occurrence supplies
an occurrence of the enlarged tempered packet. Reindex its blocks by the
residual slots and the two slots of the unique good GL factor (the private lemma
`extension`). The parameter is the selected base plus two copies of the
distinguished block.

## Supports, the group inequality and the erasure identity

In each standard family the chosen quotient occurs with coefficient one.
Character agreement and `Reads.factors` give a nonzero induction coefficient.
The input support hypothesis therefore puts each chosen occurrence in the
required scope, and `Reads.covers` gives the full support assertions (the private
lemma `covers`, used at the residual and at the enlarged parameter). The group
inequality follows by applying the table index to a hypothetical equality and
using the positive GL dimension in the degree balance (the private lemma
`distinct`). The component of the full flip reduces to a single generator (the
private lemma `component`), so compatibility of the two generator maps gives the
erasure identity.

## The top comparison

Finally the equality of factors identifies both GL lengths of the mark. The top
comparison statement then applies with the pullback through the table
permutation, the negative model and the positive comparison for this range of
lengths. The remaining fields of `MixedBranch.FamilyTable` are read off from
`MixedTableModel.Data`.
