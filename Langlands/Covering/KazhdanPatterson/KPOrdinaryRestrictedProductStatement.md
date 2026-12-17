# Products of ordinary operators with the outside finite level

`KPOrdinaryRestrictedProductStatement` uses the local residual commutator hypothesis of `KPRankTwoLocalResidualStatement`. Fix a number field with compact additive adelic quotient. There is a common positive volume ratio $c$ as in `KPOrdinaryHaarScale`. Fix any finite set $V$ and continuous identifications with the arithmetic completions. Write $Y(f)$ for the product of the finite test operators at $V$, with the transported Haar measures.

There are bounded ambient operators $L(g)$ for smooth compact archimedean kernels $g$. They have range fixed under the spherical subgroups outside $V$ and commute with the local actions at $V$. The global restricted integral equals $c\,Y(f)L(g)$, and the discrete compression of $Y(f)L(g)$ is trace class.

For any irreducible summand $P$ with a nonzero weight for some product, there is an irreducible unitary archimedean representation $\sigma$ occurring isometrically in $P$. For any admissible irreducible finite factors $\tau_p$ occurring in $P$, all these products have weight

$$
\operatorname{tr}\sigma(g)\prod_{p\in V}\Theta_{\tau_p}(f_p).
$$

This is the operator version of `KPOrdinaryRestrictedTraceStatement`. The common coefficient in restricted integration cancels the volume in the weight. Thus a tuple with all finite characters equal to one leaves just the infinite trace, including for a contributing residual summand.
