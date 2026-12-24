# Ordinary Jacquet transfer from individual matching tests

`StarOrdinaryTransferStatement` reduces the ordinary transfer in [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix C, pp. 171–173, to test hypotheses. The normalization is that of the diagram before Proposition C.4.1. This derived criterion uses `StarTransferTestsStatement` to obtain compatibility with the order-one operators.

Fix two stable factors and a split $x$ at the source with corresponding vector $y$ at the target. Their orders must count, respectively, the selected occurrences with nonzero and zero coordinate at $x$. Take ordinary tests and paired evaluations satisfying the separation, finite interpolation and simultaneous descent conditions of `StarTransferTests` for these stable spaces and the ambient Jacquet operator.

At each endpoint take ECR2 data and the ECR2 identity at the vector shifted by the Arthur element. `Matched` requires a finite complex expansion of each supported test on irreducible characters. Every term must be supported and match a single tensor for the chosen embedding. Its ordinary evaluation reads that test in the prescribed rank. Its paired evaluation on the two endpoint vectors is the group index times the product of the connected values on the two endoscopic packets. This is a condition on the input evaluations. The product is `Endoscopic.value`, with the positive test first.

At the source, `Graded` requires each evaluation either to read a full test through the source projection or to vanish on the source rank with zero paired evaluation on the input vectors. `Other` requires that, for a full even orthogonal source, tests on the complementary component be realized by finite linear combinations of evaluations having zero input product.

These hypotheses yield `StarJacquetTransfer` for this pair of vectors, including the source rank, both component clauses at the source, and the supported target identity. The existence of matching expansions, interpolation and descent remains a separate analytic input.
