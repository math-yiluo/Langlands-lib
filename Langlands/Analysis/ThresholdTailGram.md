# Boundary cancellation with several thresholds

`HasThresholdTailGram` generalizes the Gram comparison of `CauchyTailGram` to a finite family of thresholds. Write $E,P$ for synthesis by the original vectors $e_i$ and their compressed vectors $p_i$. Let $W_j,B_j$ synthesize the tails and boundary values at threshold $q_j$. The assumptions are

* $E^*E=P^*P+\sum_j W_j^*W_j$ as Gram matrices.
* For each $j$, the positive diagonal rates $D_j=\operatorname{diag}(d_{ji})$ satisfy $B_j^* B_j=D_j W_j^* W_j + W_j^* W_j D_j$.
* For each nonzero tail column $w_{ji}$, the spectral value $s_i$ satisfies $s_i+d_{ji}^2=q_j$.
* The ranges of the $B_j$ are mutually orthogonal.

These relations arise by pairing sums of decaying exponentials whose boundary values at different thresholds are orthogonal. The comparison allows several nonzero columns $w_{ji}$ for the same $i$ and different $j$.

Suppose $e_i$ are orthonormal. `contraction` gives a contraction from input coefficients to the family of tails, supported on $s_i<q_j$. Put $S=\operatorname{diag}(s_i)$, $B=\sum_j B_j$. If $Bx=0$ then `cancel` gives $B_jx=0$ for every $j$. The Cauchy relation evaluated on $x,D_j x$ yields

$$
 \operatorname{Re}\langle W_j x,W_j Sx\rangle
 = q_j\|W_jx\|^2+\|W_jD_j x\|^2.
$$

`tail_energy` retains the first term as a lower bound. If $x\ne0$ and $s_i<R$ for every $i$, `HasThresholdContraction.weighted_lt` gives

$$
 \sum_j(R-q_j)\|W_jx\|^2<\sum_i(R-s_i)|x_i|^2.
$$

Combining these two estimates with the Gram splitting gives `energy_lt`, namely $\operatorname{Re}\langle Px,PSx\rangle<R\|Px\|^2$. In particular $P$ is injective on $\ker B$. The theorem `exists_subspace` gives $P(\ker B)$ with dimension $\# I-\operatorname{rank} B$ and a weak energy inequality valid also at zero. This argument imposes no upper bound on $q_j$ and gives no estimate of $\operatorname{rank} B$ by itself.
