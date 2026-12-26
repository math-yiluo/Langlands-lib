# Projecting the determinant onto an inversion parity

Fix a finite index type $I$, weights $k_j\in\mathbb N$, nonzero complex coordinates $t_i$, and two lists of signs $u_j,v_i\in\{1,-1\}$. In `SignBlock.powers` the row is a coordinate and the column is a weight. `SignBlock.matched` keeps only entries assigning the weight to a coordinate of the same sign. Their matrices are

$$
 P(c)_{ij}=t_i^{k_j}+c(t_i^{-1})^{k_j},\qquad
 M(c)_{ij}=\mathbf 1_{v_i=u_j}P(c)_{ij}.
$$

For a complex scalar $d$ define `SignBlock.parityDet` by

$$
 A_d(u,v;k,t)=\tfrac12\big(\det M(1)+d\det M(-1)\big).
$$

`SignBlock.alternant` uses the same expression with $P$ in place of $M$.

## Finite expansion

For a permutation $p$ and Boolean function $e$ on $I$, `signedTerm` is

$$
 T(p,e)=\operatorname{sgn}(p)\prod_j(t_{p(j)}^{(-1)^{e_j}})^{k_j}.
$$

Here false means zero and true means one. Write $f_c(e)=\prod_{j:e_j=1}c$ for `flipProduct`. The identity `det_matched` is

$$
 \det M(c)=\sum_{p,e\, :\,v\circ p=u} f_c(e)T(p,e).
$$

In the permutation expansion of the determinant a mismatch forces one entry to be zero. For a matching permutation, write each entry as a sum over a Boolean, expand the product of sums by `Fintype.prod_sum` and collect the inversion coefficients. At $c=-1$ their product is a sign, since its square is one. Thus, if $d=\pm1$, the coefficient $(1+d f_{-1}(e))/2$ is the indicator of $f_{-1}(e)=d$. This proves `parityDet_sum`. Taking both sign lists constant gives `alternant_sum`, the unrestricted sum of $T(p,e)$ with flip product $d$. The formulas include $I=\varnothing$.

## Sign assignments on planes

For $s.\mathrm{NO}=2(m+1)$ the function `chamberSigns` reindexes plane signs by `chamberOrder`. Under this reindexing `chamberSigns_comp_iff` identifies the condition on $p$ with the prescribed transport `pushSigns` of plane signs. The theorem `Chamber.signFibre_eq_parityDet` evaluates the [sign fibre](ProductRealRotationFibre.md) for a move $a$ as $A_d$ at the chamber weights, reindexed signs and $d=$ `flips a`. The proof uses the finite expansion above and converts the sum over the subtype `ParityMoves a` into a filtered sum. No regularity or distinctness is needed for the determinant calculation.
