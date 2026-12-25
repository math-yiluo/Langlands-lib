# Constructing the table at a selected summand with component-tempered input

The theorem `mixedComponentTableModel` proves
[MixedComponentTableModelStatement](MixedComponentTableModel.md)
(Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, §7.6): from the data
`MixedComponentTableModel.Data` it constructs `MixedComponentBranch.FamilyTable`
at the summand selected on the smaller packet by
`MixedComponentSelect.FamilySelected`. Besides the statement module it uses the
proved theorems `mixedAction`, `mixedHead`, `mixedRealization`, `mixedAubert`,
`finiteActionOrder` and `actsOfALIR`, and the two hypotheses of the statement,
`MixedComponentTopFamilyStatement` and `MixedReplacementStatement`.

The argument is the same as the one of `mixedTableModel` for
`MixedTableModelStatement`; the two statements differ in the selection input
`MixedComponentSelect.FamilyInput`, whose temperedness test is confined to the
residual group and the groups of standard degree greater than two, in the
positive input `MixedComponentTop.FamilyPositive`, and accordingly in the
assumed top comparison statement and in the target structure.

## Inverse identities

`mixedComponentTableModel` inverts both forward permutation identities. At
residual rank the selection already identifies the inverse permutation with the
dual comparison: `I.inverse` and the residual identity of the data give `inv₀`.
At ambient rank the ambient identity of the data gives the pullback `pull`.
Applying it at the label of the matched occurrence of the chosen summand, with
`I.source`, identifies the two group indices; the assigned duality
`Data.duality` on every class then gives the ambient reading `read` on the
disjoint union of classes. Combining `read` and `pull` gives the inverse
identity `inv`.

## The enlarged occurrence and its parameter

Injectivity of the residual comparison `I.P.dual`, together with `inv₀`, the
selection identity `sel.label` and the agreement `A.F = I.F` of the residual
standard families, identifies the image of the selected label with the residual
quotient at `sel.j`. The mixed action theorem `mixedAction`, applied with
`mixedHead`, `mixedRealization`, `mixedAubert`, `finiteActionOrder` and
`actsOfALIR`, gives an inner summand over the selected tempered label (the
private lemma `occurrence`). Its matched occurrence supplies an occurrence of
the enlarged tempered packet. Reindex its blocks by the residual slots and the
two slots of the unique good GL factor (the private lemma `extension`, using
`Data.one`, `Data.keep` and `Data.added`). With `sel.param` the parameter is the
selected base plus two copies of the distinguished block.

## Supports, the group inequality and the erasure identity

In each standard family the chosen quotient occurs with coefficient one.
Character agreement and `Reads.factors` give a nonzero induction coefficient.
The input support hypothesis therefore puts each chosen occurrence in the
required scope, and `Reads.covers` gives the full support assertions (the private
lemma `covers`, used at the residual and at the enlarged parameter). The group
inequality follows by applying the table index to a hypothetical equality and
using the positive GL dimension in the degree balance (the private lemma
`distinct`, from `Data.single`). The component of the full flip reduces to a
single generator, because the smaller member has one GL factor (the private
lemma `component`, from the field `one` of the member input), so compatibility
of the two generator maps, `Data.move` and `Data.erase`, gives the erasure
identity.

## The top comparison

Finally the equality of factors identifies both GL lengths of the mark. On the
line of the chain at or above its top, `Data.positive` supplies
`MixedComponentTop.FamilyPositive`, and `MixedComponentTopFamilyStatement` then
applies with the replacement statement, the pullback through the table
permutation, the negative model and the embeddings into the opposite standard
inductions. The remaining fields of `MixedComponentBranch.FamilyTable` are read
off from `MixedComponentTableModel.Data`.
