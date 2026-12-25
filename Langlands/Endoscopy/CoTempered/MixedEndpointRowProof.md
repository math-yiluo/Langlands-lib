# Proof at the split bottom pair

The theorem `Langlands.Endoscopy.CoTempered.mixedEndpointRow` proves
[`MixedEndpointRowStatement`](MixedEndpointRow.md). Its statement page
describes the local comparison of §7.6 of Atobe, Gan, Ichino, Kaletha,
Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3 (Lemma 7.6.2, printed p. 135), that it
records. The Lean proof uses only the hypotheses of the statement. The private
lemmas `select`, `first`, `odd_support` and `remainder` in the namespace
`MixedEndpointRow` carry out the three steps below.

## Choosing the constituent (`select`)

The bounded pair restriction writes the two distinct constituents with the same parameter and the same generator values on the old blocks. If the full derivative of each were nonzero, the criterion would also force the same value at the new block. For $d>2$ it must equal the old value at $d-2$. For $d=2$ it squares to one and cannot be $-1$. Separation would give identical labels, a contradiction. Choose a constituent $v$ with vanishing full derivative.

## The first derivative of $v$ (`first`)

The multiplicity is two, hence the top comparison gives vanishing of the second power on $v$. The first derivative is nonzero by the segment hypothesis, so `CuspidalDerivative.highest` makes it a singleton. Reciprocity and the negative model exclude a tempered label. By positivity it contributes to the first derivative of the entire pair induction. Since $σ$ lacks the block, the pair formula and the equality of the two deleted inductions give twice the positive column at $σ$. Its only possible non-tempered class is $q$. This proves the first derivative formula and then vanishing at $q$.

## The remaining fields of the row (`odd_support`, `remainder`)

The full pair sends the tempered remainder of the base column to tempered classes by the support hypothesis. For the shorter induction `SemisimpleQuotient.heads` places every constituent among the non-tempered heads. The other constituents of the positive column at $v$ are tempered with bottom multiplicity three. If the third derivative vanishes on their sum, positivity gives the same vanishing on each. `JacquetTable.Previous` at this odd multiplicity makes the second power twice a tempered singleton. Thus its sum also has tempered support. Finally, the non-tempered head at $v$ cannot occur in another positive column except as its head, which identifies the two inducing labels by injectivity. This gives all fields of `MixedEndpoint.Row`.
