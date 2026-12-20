# The maximal arrow in paired coordinates

`PairedDescentStatement` specializes the extension argument in AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Theorem 6.5.1, Step 5, pp. 117–118. The input
`PairedExtension.Formulas` is the product formulation of Lemma 6.3.1,
pp. 106–107. This file states the conditional implication.

Fix a residual packet occurrence and write $c$ for its full class. Assume
its total Arthur weight is nonzero and the reflection satisfies the product
transfer identity. In `PairedModels` the two maximal section spaces are in
coordinates for the external product of the GL and residual representations
and its pullback by the inverse lift. The forward map is the normalized
intertwiner. The return map is induced by the extension of the product
representation, including the pairing. Separate formulas for these two
arrows ensure that their composite uses the pairing once.

The evaluations of both quotient maps have the form $q\otimes q_0$ in
induction by stages. Here $q$ belongs to `PairedExtension.Standard` and
$q_0$ is the residual projection. On the standard slices the return map
acts by the Whittaker-normalized operator tensored with the identity. The
reflection clause of `Formulas` specifies the action on the maximal
induction, including arbitrary sections in the translated space. The chart
in `Standard` gives the GL descent relation between the two operators.
These are the data needed for the quotient part of `ExtensionDescentStatement`.

With the matched reordering data of that statement, the conclusion gives
both naturality squares, injectivity of the maximal arrow and transport of
the paired composite to `Model.paired`. Injectivity in the product model
is an analytic input. The statement also requires the coordinate formulas,
convergence and continuation hypotheses, and the specified packet and
transfer data. It makes no assertion about the scalar by which the paired
operator acts on a constituent.
