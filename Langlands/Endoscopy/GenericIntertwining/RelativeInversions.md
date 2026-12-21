# Inversion factors with a change of Levi

`RelativeInversionsStatement` makes the Weyl translate in AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Proposition 1.7.2 explicit on the two sets of labels used in Appendix A.6, pp. 151–156. It is a combinatorial step in the p-adic calculation and is independent of the local field.

For an arrow $a:L\to M$ and source functions $ε$ on restricted dual weights and $λ$ on reduced labels, write

$$
m_{L,M}(a;ε,λ)=
\left(\prod_{z\in Z_L,\,-az\in Z_M} λ(z)\right)^{-1}
\prod_{β\in T_L,\,-aβ\in T_M} ε(β).
$$

Here $Z_L$ is `ClassicalFold.labels L`, $T_L$ is `ClassicalWeight.positiveWeights L`, and $(aβ)(y)=β(a^{-1}y)$. The two tests for negativity use the positive sets **of the target**.

Let $B$ be any factor data with the weight and folded realizations of the path $L\xrightarrow{a}M\xrightarrow{b}N$, with $a$ relative. Set $ε=B.\mathrm{epsilon}$ and $λ(z)=(B.\mathrm{rank}(z)).\mathrm{factor}$. The three multipliers, originally all indexed in the source, satisfy

$$
\begin{aligned}
 B.\mathrm{first} &=m_{L,M}(a;ε,λ),\\
 B.\mathrm{second}&=m_{M,N}(b;ε\circ a^{-1},λ\circ a^{-1}),\\
 B.\mathrm{direct}&=m_{L,N}(ba;ε,λ).
\end{aligned}
$$

There is no stabilizer hypothesis. When $L,M$ are standard with classical diagram actions (`Form`), the rank-one shape of $a^{-1}z$ in $L$ equals the shape of $z$ in $M$ for every $z\in Z_M$. Thus a lambda factor computed from that shape and a common splitting can be evaluated directly in $M$. The result does not assert that the three multipliers alone form a cocycle. The lift discrepancy also enters the operator law.
