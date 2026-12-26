# Proof of the positive comparison through the mark

`Langlands.Endoscopy.CoTempered.mixedPositive` proves
[`MixedPositiveStatement`](MixedPositive.md), the positive comparison in the
marked calculation of AGIKMS §7.6, Lemma 7.6.2. From `MixedPositive.Line` it
builds `MixedTop.FamilyPositive` with the operators `cut (keep G) (full e)`.
Each full induction is applied after its input is projected to the chosen
family `keep G`. Besides the hypotheses of the statement, the proof uses
`jacquetCriterion` from [`JacquetCriterionProof`](JacquetCriterionProof.md).

## Halved second powers

For each second Jacquet power, `half` takes half of the natural coefficients of every singleton column, then extends linearly by `Finsupp.linearCombination`. At the lengths where all these coefficients are even, `twice` shows that doubling recovers the given power on each singleton and hence on every finite sum.

## Positive inductions on the family

Restrict the full inductions to inputs in the selected family. Both residual groups are retained (`retained`), so the summands of the two marked inductions are still present. Agreement of the enlarged standard character and `Reads.factors` give the required support of standard modules. On an intermediate column the bounded branching law gives an occurrence with the old parameter plus the two specified blocks. Injectivity of the table code identifies that occurrence with the one being tested. The projection laws transport the pair identities and commutation with higher Jacquet operators.

## The coincident case

Suppose $t=d$. In `bottom`, count the bottom block in the replacement balance. The removed multiplicity is $(m-2)+1+1=m$ and no added block has length $d$. Thus the tempered base lacks this block. The lower block, when required, is retained because every removed block is at $d$. The selected member supplies the parameter identity for the entire tempered base packet since the parameter depends only on the key. Use the top Jacquet criterion, the given odd predecessors and the split models to apply `MixedEndpointRowStatement` at each such member. The bounded source restriction puts all constituents of its full pair in the family. The endpoint projection law therefore transfers these rows to the restricted inductions.
