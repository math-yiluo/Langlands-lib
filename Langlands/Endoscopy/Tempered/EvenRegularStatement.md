# Trace normalization for the even special orthogonal group

`Langlands.Endoscopy.EvenOrthogonal.EvenRegularStatement` gives the matrix
calculation in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix D.5,
pp. 191–192, with the positive simple vectors of Appendix A.3.

Let $F$ have characteristic zero, $d\in F^\times$ and $n=m+1$. Use the
rational space $H^m\perp\langle 2,-2d\rangle$ of
`Langlands.Endoscopy.Classical.EvenOrthogonal`. There exists an element of
its special orthogonal group with diagonal entries $2^m,\ldots,2$ on the
first $m$ coordinates, $1,1$ on the last plane and the reciprocal entries
on the paired coordinates. Over every Galois extension $K/F$ containing
$r$ with $r^2=d$, the same diagonal represents it in `sourceMatrix`
coordinates, where the middle plane has coordinates $x+ry,x-ry$.

The chain in `Simple m` has rows $1,\ldots,m$ and columns $2,\ldots,n$.
The fork adds row $m$ and column $n+1$ when $m>0$. In this numbering
`positiveSimple` is the indicated matrix unit minus its reflection across
the antidiagonal. Write $X_i$ for this vector and $Y_i=X_i^t$ for
`negativeSimple`. Then $\operatorname{tr}(X_iY_j)=2\delta_{ij}$ and the
specified element conjugates $\sum_iY_i$ to $\sum_i Y_i/2$. This gives
the conjugation used for condition (‡) in split coordinates with a
conjugator defined over $F$. For $m=0$ the two sums are empty. The
statement does not classify rational nilpotent orbits.
