# Lifting an adjoint torus fixed point

`Langlands.Endoscopy.Data.OutTorusLattice.exists_fixed` gives the matrix argument underlying the fixed torus step in Kottwitz and Shelstad, *Foundations of Twisted Endoscopy*, §2.1, p. 19, in the kernel calculation following (2.1.8). It works with exponentials and commutation on the Lie algebra. The proof below derives this form directly using `OutTorusRoots`.

Let $g$ be a complex matrix subspace stable under conjugate transpose and commutators. Let $t$ be a maximal commutative real subspace in its skew-Hermitian part. Suppose a unitary $d$ with $d^m=1$, $m>0$, preserves $g$ and $t$ under conjugation. Write $\sigma(H)=dHd^*$ on $t$. Assume that $\sigma$ fixes $H_0\in t$ and that every skew-Hermitian member of $g$ commuting with $H_0$ belongs to $t$. Given $Y\in t$ for which $\exp(\sigma Y-Y)$ commutes with every member of $g$, there is $Y_1\in t$ fixed by $\sigma$ for which $\exp(Y-Y_1)$ also commutes with every member of $g$.

## Testing centrality by phases

Write $p(a)=\exp(ia)$ for real $a$. For a nonzero weight vector $X$ of weight $\alpha$ and $H\in t$, the weight equation reads $HX=X(H+i\alpha(H)1)$. Exponentiating the intertwining relation and splitting the exponential of the commuting sum yields

$$ \exp(H)X=p(\alpha(H))X\exp(H). $$

Since $\exp(H)$ is a unit, commutation is equivalent to $p(\alpha(H))=1$, even for a zero weight. To deduce commutation throughout $g$ it suffices to check the phases for simple weights ordered by $H_0$. Multiplicativity under addition and `positive_induction` give the positive weights. Conjugate transpose supplies opposite weights and regularity handles those vanishing at $H_0$. The joint eigenspace result `commute_of_weights` then gives the conclusion.

## Choosing and averaging logarithms

The inverse conjugation preserves both subspaces since $d^*=d^{m-1}$. Conjugating a witness $X$ by $d^*$ gives a witness for $\alpha\circ\sigma$. Pullback preserves positivity since $H_0$ is fixed, and pulling a decomposition back by the inverse rules out a decomposition of the pullback of a simple weight.

By hypothesis, $p(\alpha(\sigma Y))=p(\alpha(Y))$ for every weight. Use a single choice of real representative for each value in the image of $p$, namely `Function.invFun phase` on that image. For each simple $\alpha$ let $a_\alpha$ be the representative of $p(\alpha(Y))$. Then $a_{\alpha\circ\sigma}=a_\alpha$. By `prescribe` there is $Z\in t$ with $\alpha(Z)=a_\alpha$ for all simple weights. Inductively $\alpha(\sigma^j Z)=a_\alpha$ for every $j\ge 0$. Therefore

$$ Y_1=\frac{1}{m}\sum_{j=0}^{m-1}\sigma^j Z $$

is fixed and still has these same real simple weight values. Hence $p(\alpha(Y-Y_1))=1$ for every simple weight, giving the asserted commutation. Choosing representatives before averaging ensures that the actual real values being averaged agree across the orbit.
