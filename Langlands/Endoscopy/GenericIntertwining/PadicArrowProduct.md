# P-adic product with the translated parameter

`PadicArrowProductStatement` specializes `ModelProduct` to the individual Weyl operators of AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.7, Proposition 1.7.2 and Appendix A.6, pp. 151–156. This is a conditional reduction for p-adic fields. The archimedean application is separate.

Fix the local constants $C$, the splitting $S$ and a continuous family $V_β$ of Weil–Deligne pairs. `PadicClassical.arrow` for $a:L\to M$ is the inverse product of lambda factors over positive reduced labels sent to negative labels of $M$, times the product of epsilon values at $1/2$ over positive dual weights sent to negative weights of $M$. The lambda factors use $S$ and the source shape. All factors use the same reciprocity and epsilon system, additive character, self-dual measure and Frobenius choices. Write $m(a,V)$ for this scalar.

Suppose `ModelProduct` holds for the frame and three parabolics. Take standard signed Levis $L,M,N$ with classical diagram forms at $L,M$, allowed relative elements $a:L\to M$ and $b:M\to N$, and a continuous ambient pair with a `ClassicalMatrix.Model` on all positive weights of $L$. The auxiliary index $Q$ of this model has all those weights returning. Its existence as an index, stability of the fibres and continuity of the subpairs are addressed by `PadicMatrixPathsStatement`. Here we use the stability and continuity proofs explicitly to define $V_β$ to be the actual subpair on each fibre. The split choice requires trivial diagram action at $L$.

Let $r,s,t$ be pinned lifts for $a,b,ba$ with a specified lift product. Assume irreducibility of the inducing representation $π$, the signed GL occurrences for the model torus, and the two indicated identities of the same-Levi families, namely composition in the source and conjugation by $r$. The formula in the final induced representation is

$$
 T_t(π,m(ba,V)) = \operatorname{Ind}(\mathrm{cast})\circ
 T_s(rπ,m(b,aV))\circ T_r(π,m(a,V)),\qquad (aV)_β=V_{a^{-1}β}.
$$

Here $T$ is `Lift.normalizedOperator` for the given family. `pr.cast` identifies the iterated translate with the direct translate. Both the middle inducing representation and its weight data have been transported. There is no assumed invariance under $a$. This calculation does not establish `ModelProduct`, construct the inducing parameter or prove regularity and meromorphic continuation of the same-Levi operators.
