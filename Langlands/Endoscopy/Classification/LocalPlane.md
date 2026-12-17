# The two planes for split SO₃

These examples test the degree boundary in [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Hypotheses 1.10.4 and 5.1.1 (pp. 32–33 and 97). They use the two nonarchimedean special linear factors of §1.5 (pp. 19–21) and their interchange in §1.10 (p. 32). They are direct constructions in the conventions of `Classification.StandardDegree`.

For any topological space $W$ with a group structure, `Index.plane W false` uses the standard two-dimensional representation of the Deligne factor of $(W\times\mathrm{SL}_2)\times\mathrm{SL}_2$. `Index.plane W true` uses that of the Arthur factor. Each defines a parameter for `Index.oddSO 1`, whose standard degree is two, the same as for the full split orthogonal plane.

`planeRep` checks that the Weil restriction is constant at the identity, hence continuous, semisimple and bounded. Each matrix entry on the two special linear factors is one coordinate polynomial. To check `ForOddSO`, `plane` uses the alternating form $x_0 y_1-x_1 y_0$ from `Parameter.ParityExamples`. The Gram determinant is one. Acting on both arguments multiplies the form by the determinant of the chosen matrix, also one. The same determinant identity gives the prescribed determinant character. This constructs parameters without any packet assumptions.
