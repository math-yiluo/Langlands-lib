# Polynomial bounds for a cleared expansion of a grouped sum

`DatumGramContour.HasClearedLaplaceExpansion` is a sufficient condition for the decay step in an interval shift of the kind used by Mœglin and Waldspurger (1989, §III.6). At each point of the strip the grouped value is the value at zero of a complex differentiable function $G$ on an auxiliary closed disc. The disc has radius $|S|R$ with $R>0$ fixed. For a polynomial $P(z)=\prod_{j\in S}(z-q_j)$ whose roots can move with the strip point, the identity required away from its roots is
$$
P(z)G(z)=\sum_{j\in W} L_{i(j)}(\lambda+s_j)c_j.
$$
Here $L_i$ is `laplaceWeight`, $\lambda$ is the line parameter, and the shifts $s_j$ belong to one compact set. The coefficients satisfy $|c_j|\le B(1+\|v\|)^N$ uniformly, for the original imaginary centre $v$ and a common nonnegative $B$ and natural $N$. Both shifts and coefficients can depend on the strip point and $z$.

For a smooth compactly supported profile and a chart matching the block ranks, `clearedDecay` applies `laplaceWeight_perturbed_strip` to each summand with exponent $p+N$, where $p$ is one more than the real dimension of the centre. Summing the bounds gives the required estimate for $P G$. At a root this product vanishes. The maximum modulus estimate in `HasClearedIntervalStripDecay.decay` then removes the factors without reducing the exponent. With almost everywhere slice differentiability and joint measurability on the original strip, `regular` gives `IsRegularIntervalStrip` for the grouped function. This argument assumes the expansion and the indicated regularity of the sum.
