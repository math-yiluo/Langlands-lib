# The top-length comparison for the marked mixed member with component-tempered input

`MixedComponentTopFamilyStatement` constructs the data `MixedLabel.AtTop` used in the Jacquet argument of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, §7.6, Lemma 7.6.2. This is the case where the GL block is on the line of the chain and its length $n$ is at least the top length $t$. The conclusion is the comparison for the two specified quotients. `MixedDescentStatement` then applies to these data.

Use the smaller marked summand, the same two GL lengths and GL class, and the same residual standard family as in the Jacquet selection. The two inverse identifications relate the Aubert maps to the table permutation. The statement takes a negative derivative model `JacquetNegative` for the original line and the embedding of standard heads into the opposite inductions. Its positive input `MixedComponentTop.FamilyPositive` concerns the operators on the same table.

* At length $n$ the induction operator contains the summands of the two realized inductions. The standard operator contains the factors of the ambient standard modules.
* The tempered constituents of the segment inductions have the indicated parameter. At lengths strictly above $d$ in the relevant range one has the pair derivative formula, divisibility by two for the second derivative and commutation with the standard operator.
* If $t=d$, the remaining hypothesis is the standard module comparison `MixedEndpoint.Row` at length $d$ for the residual labels.

The negative model, these operator comparisons and the quotient identifications are hypotheses. The absence of a block of the given parity at or above $t$ in the reduced base, the two projected negative strings and the four specific nonzero coefficients of the descent are derived.

The selected label here comes from `MixedComponentSelect.FamilyInput`. Its membership restrictions enter through selection. The two inductions still use `MixedTop.Contains` on the whole table.

The selection uses `MixedComponentSelect.FamilyInput`. Its temperedness test is confined to the residual group and the groups of standard degree greater than two. The calculation uses the selected occurrences with that degree restriction.
