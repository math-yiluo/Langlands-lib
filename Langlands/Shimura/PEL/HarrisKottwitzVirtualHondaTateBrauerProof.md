# Descent from one chart and application of Brauer–Hasse–Noether

`virtualBrauer` proves `VirtualBrauerStatement` by taking the common extensions to be completions of the number field, using the canonical maps from the corresponding rational local fields. Nontriviality excludes size zero.

At one place above $2$, the dimension formula for a matrix chart forces positive finite rank. To descend centrality, tensor a central element $x$ with $1$. Its image in the matrix algebra is scalar, so $1\otimes x=a\otimes1$. Applying a linear functional on the completion taking $1$ to $1$ exhibits $x$ as a ground-field scalar. For a proper two-sided ideal, extend the quotient map to the completion. Its source is simple and its target nonzero, so the extended map is injective. For each element of the ideal, slicing its vanishing pure tensor shows that the element is zero. This proves simplicity.

Regard $C$ as a central simple algebra. Each infinite completion is algebraically closed because $M$ is totally complex. Its splitting chart and the finite charts therefore meet the hypotheses of `Langlands.Brauer.numberFieldBrauerSplitting`, which gives the required global isomorphism.
