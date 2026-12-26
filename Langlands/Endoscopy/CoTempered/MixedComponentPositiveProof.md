# Proof of the positive comparison through the mark with component-tempered input

The theorem `Langlands.Endoscopy.CoTempered.mixedComponentPositive` proves
[`MixedComponentPositiveStatement`](MixedComponentPositive.md), the marked
positive comparison of AGIKMS §7.6 (Lemma 7.6.2) on the selected family. It
builds the structure `MixedComponentTop.FamilyPositive` field by field from
`MixedComponentPositive.Line` and the hypotheses of the statement. The private
lemmas `half`, `twice`, `bottom` and `retained` in the namespace
`MixedComponentPositive` carry out the steps below.

## Divided operators (`half`, `twice`)

For each second Jacquet power take half of the natural coefficients of every singleton column, then extend linearly by `Finsupp.linearCombination`. At the lengths where all these coefficients are even, doubling recovers the given power on each singleton and hence on every finite sum.

## Restricting to the family

The inductions of `FamilyPositive` are the full inductions of the line followed by the cut to the family. By `retained`, when the group index of a key lies in the chosen family, every irreducible class of its group is kept. Both residual groups are retained, so the projection law `MixedProjection.Laws.inside` keeps the summands of the two marked inductions. Agreement of the enlarged standard character and `MixedTableScope.Reads.factors` give the required support of standard modules. On an intermediate column the bounded branching law gives an occurrence with the old parameter plus the two specified blocks. Injectivity of the table code identifies that occurrence with the one being tested. The projection laws `MixedProjection.Laws.pair` and `MixedProjection.Laws.commutes` transport the pair identities and commutation with higher Jacquet operators.

## The endpoint when $t=d$ (`bottom`)

Suppose $t=d$. Count the bottom block in the replacement balance. The removed multiplicity is $(m-2)+1+1=m$ and no added block has length $d$. Thus the tempered base lacks this block. The lower block, when required, is retained because every removed block is at $d$. The selected member supplies the parameter identity for the entire tempered base packet since the parameter depends only on the key. Use the top Jacquet criterion `jacquetCriterion`, the given odd predecessors and the split models to apply `MixedComponentEndpointRowStatement` at each such member. The bounded source restriction puts all constituents of its full pair in the family. The endpoint projection law `MixedProjection.Laws.endpoint` therefore transfers these rows to the restricted inductions.
