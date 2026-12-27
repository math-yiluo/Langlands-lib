# Multiplicities in a realized induction column

This is the counting step for the equal-pair comparison in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §7.5 and Appendix C, Theorem C.4.4(1). It connects the decomposition of the actual tempered induction to the natural-number operator on ambient irreducible classes.

For a packet presentation $p$ and operators $O$, `StarPairColumn.Multiplicities` requires the following on the columns of an operator $A$ indexed by residual occurrences. For each class in the target group the coefficient must be a Jordan–Hölder multiplicity of its model in the induction `O.ind p c`, where $c$ is the residual class. Coefficients at other groups must vanish.

`StarPairMultiplicityStatement` assumes compatibility of the operators at the target key, good tempered fibers with labels distinguishing blocks, agreement of the labels on retained positions and a prescribed multiset of inserted labels. Under the multiplicity hypothesis there is a `StarPairColumn.Column` for exactly $p$ with those labels and operator. Thus its summand counts and the packet correspondence can be used with the same parabolic model as the original induction. The hypothesis on the operator concerns the actual induced representation and does not require any choice of packet splitting.
