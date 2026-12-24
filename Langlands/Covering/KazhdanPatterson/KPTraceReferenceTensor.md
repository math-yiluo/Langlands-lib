# Factoring a normalized tensor with prescribed central measures

`KPTraceReferenceTensorStatement` applies to a quotient $q$ of a restricted product of locally compact second countable Hausdorff groups with levels $K_i$. Assume centrality of $q(x)$ is equivalent to centrality in every coordinate, and let the quotient split topologically as a commutative factor times a group $M$. Use Haar measures on the split factor, the centre of $M$ and the local centres, with the topology and Borel hypotheses in the declaration.

Fix a nonzero scalar $c$ and a `kpTraceProjectedReference` for these local measures and the split centre measure. Assume the reference projections agree on lifts of central coordinates. Let a compactly supported continuous test on the quotient pull back to a product of continuous compactly supported local tests, equal to one on the levels cofinitely. Fix a continuous character on the centre of $M$. Cofinitely, assume that translating any level element by a central element and weighting the local test by the restricted character gives the indicator of the local reference level preimage.

Then cofinitely the local central averages at the identity equal one. At each point of the restricted product the product of local central averages is exactly the central average of the normalized split test on the $M$ coordinate, with normalization $c$.

## Proof and specializations

On the cofinite set where both indicator identities hold, the weighted translate equals the local reference function. Integrating at the identity gives the unit averages. `split_product` gives a product multiplied by the integral of the global reference function, which is $c$. `kpTraceNormalizedSplit_average` cancels this factor.

The linear specialization uses the power map on central coordinates and assumes that taking the indicated power preserves and reflects central level membership cofinitely. Triviality of the restricted character on the central levels outside finitely many indices supplies the weighted identity. In the covering specialization the reference uses projection. `kpTrace_tensor_tail` gives the weighted identity for genuine factors with the inverse coefficient character and the prescribed support over the levels. In both cases `kpTraceProjectedProduct.global` supplies continuity and compact support. These forms allow the same reference integral to be used in the two factorizations when their projected measures agree.
