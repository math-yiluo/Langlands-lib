# Realization of a highly non-tempered summand on the common field

`ComponentMarkStatement` gives packet and parameter coordinates for the summands in AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups* (arXiv:2410.13504v3), Definition 6.4.1 and Lemma 6.4.2, pp. 109–113. It is a derived construction for the component-tempered version of the standard module. It uses the actual splitting and keeps its inclusion in the conclusion.

Fix a packet table with block coordinates, transfers and operators, a presented co-tempered parameter, a one-block presentation, and a count with a splitting of the induction. Also fix the common field data and a `ComponentStandardRow` for one inducing occurrence. This row includes the standard module with its positive multisegment, the degree balance and, in odd Arthur length, a central induction model. The latter includes a splitting in a tempered packet and a character comparison for the central block.

The conclusion first gives one `ComponentInducing` for the row. This uses the fixed place, additive character and measure, the specified GL block and the tempered parameter plus paired segment parameters for the ordinary parameter. For **every** summand of that occurrence satisfying `IsComponentHNT` with Deligne length one and the block's Arthur length, there is then a `ComponentSelection` for these same data. Its inclusion equals, pointwise, the inclusion of the given summand in the splitting followed by the equivalence to the binary induction.

The choice of the inducing parameters thus precedes the choice of a summand. Existence of a highly non-tempered summand is a separate question, treated under the hypotheses in `ComponentHNTExistenceStatement`. No comparison of operators is assumed or concluded here.
