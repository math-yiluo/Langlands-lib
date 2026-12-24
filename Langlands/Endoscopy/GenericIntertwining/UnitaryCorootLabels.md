# The two kinds of unitary coroot fibres

For a standard unitary Levi $L$, let $I_\chi$ consist of the absolute positions whose standard coordinates restrict to $\chi$, and let $i^*$ denote reversal. The lines over a positive restricted coroot $\beta$ are the positive absolute coroots restricting to $\beta$.

`UnitaryCorootLabelsStatement` writes $\beta=\chi-\chi'$ with both weights standard and $\chi$ represented by a position on an initial general linear interval. It supplies the following bijections, including the action of diagram descent.

* When $\chi'\ne-\chi$, `InducedLabels` identifies the lines with two copies of $I_\chi\times I_{\chi'}$. The labels at $(i,j)$ are $e_i-e_j$ and $e_{j^*}-e_{i^*}$. Descent interchanges the copies.
* When $\chi'=-\chi$, `AsaiLabels` identifies the lines with $I_\chi\times I_\chi$ by $(i,j)\mapsto e_i-e_{j^*}$. Descent interchanges the two entries.

These are the absolute coordinate sets for the induced and signed Asai representations in the unitary block calculation of AGIKMS, Appendix A.6, Lemma A.6.1. The description includes the roots with one endpoint on the middle interval and the fixed lines in the Asai square.
