# Descent of the toral part of a reduction

`Langlands.Ngo.Local.DiscToralResidueStatement` is a derived lemma for
the fixed affine flags in Ngô, *Le lemme fondamental pour les algèbres de
Lie*, §3.7, pp. 46–47. It addresses the variation of the reduced Lie
element when the value of its characteristic map stays fixed.

Let $G$ be split pinned over a field $k$ with characteristic map $\chi$.
Write $T$ for the pinned torus, $B$ for the positive Borel and $U$ for
its unipotent radical. Fix a $k$-embedding $i:K\to L$ of fields with
$K$ algebraically closed. Suppose $Y\in\mathfrak b(L)$ and $\chi(Y)$ is
the extension of a $K$-point of the toral quotient. Then there is a
$\xi\in\mathfrak t(K)$ whose image in $\mathfrak g(L)$ differs from $Y$
by an element of $\mathfrak u(L)$.

The underlying idea is to contract the unipotent term and then use
finiteness of the toral quotient map. The statement allows singular
$Y$ and imperfect $L$. This matters for differentiating a family over a
function field, where the toral term coming from $K$ has derivative zero
for every $K$-derivation.
