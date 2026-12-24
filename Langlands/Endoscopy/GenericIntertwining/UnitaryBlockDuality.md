# Duality of opposite unitary Artin blocks

Fix a quadratic extension $D/F$ in the common closure and a Weil lift $s$ outside the subgroup. Write $X^s$ for precomposition by $x\mapsto s^{-1}xs$ on the Weil factor. The signed Asai representation uses the sign associated to a residual degree $r$.

`UnitaryBlockDualityStatement` first asserts that, if $Z$ represents the class of $(X^s)^\vee$, then the Artin factor pair of the signed Asai representation of $Z$ is equivalent to the dual of the corresponding pair for $X$, with the same $r$ and $s$.

For a linear Levi with `ArthurNormalization.UnitaryBlockPairs`, let $\beta=\chi-\chi'$ be a nonzero restricted coroot written as a difference of standard weights. If $\chi'=-\chi$, assume the standard parameter at $\chi'$ is the conjugate dual at $\chi$ in the preceding sense. The second assertion gives an equivalence from the dual of the prescribed pair at $\beta$ to the pair at $-\beta$. It covers both induction of a mixed factor and signed Asai factors. In each assertion the equivalence is one of Weil–Deligne pairs, so it accounts for monodromy.

This is the duality step used for the two signs of a returning root in the unitary case of AGIKMS, Appendix A.6, Lemma A.6.1. The conjugate dual hypothesis in the square case comes from the two opposite general linear weights of a tempered unitary Levi parameter.
