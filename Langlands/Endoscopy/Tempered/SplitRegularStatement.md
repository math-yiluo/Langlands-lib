# The regular orbit for split symplectic and odd orthogonal groups

`Langlands.Endoscopy.SplitBC.SplitRegularStatement` gives the explicit
conjugation establishing condition (‡) for these two families in Atobe,
Gan, Ichino, Kaletha, Mínguez and Shin,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix D.5,
pp. 189–191. It uses the matrix models of `Langlands.Endoscopy.Classical.SplitBC`
with the positive root vectors of Appendix A.3. The matrix identities
make sense over any field of characteristic zero.

Write $X_i$ for the positive simple root vectors and $Y_i$ for
`negativeSimple`. The latter is $X_i^t$ except at the final short root
of the odd orthogonal group, where it is $2X_i^t$. Put
$c_i=\operatorname{tr}(X_iY_i)$, the value of `simpleTrace`. The first
conclusion gives $c_i=2$ away from the final root and $c_n=1$ for the
symplectic or $c_n=4$ for the odd orthogonal final root.

With positions numbered from one, `regularScale` specifies the first $n$
entries of a diagonal matrix $t_0$ as $2^{n-i}$ in the symplectic case
and $2^{n+2-i}$ in the odd orthogonal case. The remaining entries are
the reciprocal entries in reverse order with middle entry one in odd
dimension. The second conclusion exhibits this element of the rational
torus in `points` and gives the matrix equality
$$
t_0\left(\sum_iY_i\right)t_0^{-1}=\sum_i c_i^{-1}Y_i.
$$
Thus the sum for the opposite splitting and the trace-normalized sum
lie in the same rational conjugacy orbit. At rank zero the sums are empty.
