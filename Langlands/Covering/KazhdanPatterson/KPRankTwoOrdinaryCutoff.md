# Ordinary rank-two cutoff identity

`ordinaryAction` is the canonical integrated action on the automorphic Hilbert space, with integrability supplied by continuity and compact support. `OrdinaryCutoffExpansion F` describes the following identity for this action over a number field $F$.

One translation at infinity of the canonical height cutoffs gives compact measurable sets $C_R$ whose complements tend to zero in measure. For each finite set $V$ of finite places there is a family $z_i$ of pairs of Hecke characters evaluated on the outside uniformizers. Each local pair is Hermitian with trace of absolute value at most two.

Take adelic tests $u,v$ left invariant under the standard compact at infinity, with $u$ also left invariant under the standard compacts outside $V$. Write $A$ for `ordinaryAction` and let $B=a A(u) A(v)^*$. There are summable coefficients $c_i$ and a function $J_0$ satisfying `LineAsymptotic atTop id`. For each outside word $l$, put $T=W_l B$ with $W_l$ its ordinary Hecke operator. If the discrete compression of $T$ is trace class and $T=a' A(w)$, then

$$
 \operatorname{ordinaryCutoffTrace}_{C_R}(T)+J_0(R,l)+\sum_i l(z_i)c_i
 = a'\int_{C_R} \operatorname{canonicalPeriod}(w,x)\,d\mu(x).
$$

Here $\mu$ is the canonical quotient measure. The parameters are independent of both tests and the coefficients are independent of the word.

## Proof

`ordinaryCutoff_period` compares the continuous diagonals of the product and single-test presentations by `HasContinuousDiagonal.unique`. Integrating the product diagonal and using `ordinaryCutoffTrace_split` separates the contribution from the orthogonal complement of the discrete spectrum.

`ordinaryCutoffExpansion` absorbs $a$ into $u$ by linearity of the integrated action. It applies `borelContinuous` to both translated tests using `exists_borelTranslation`. Right invariance of the quotient measure preserves the bound on the complements of the translated cutoffs. Translating the word test back preserves its section identity by `RealizesSectionWord.leftArgument`, so the resulting product represents $T$. The change of variables in `continuousDiagonal_leftArgument` transports the Borel expansion to the same cutoff as the period. Restoring the fixed terms in this expansion gives the equality above.
