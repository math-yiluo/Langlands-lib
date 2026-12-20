# A common inducing embedding from values at the identity

This criterion is derived from normalized induction in stages for the two
inclusions in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Theorem 6.5.1, Step 3, pp. 115–116. It explains how
to recover the embedding that occurs before induction in the comparison
of the two Weyl integrals.

In `MainDiagram.ChamberEmbeddingStatement` take a second countable ambient
group, a reflection with maximal Levi $L$, and a fiber of the diagram.
Identify its two maximal inductions with induction of $\pi$ and its Weyl
translate, and the two refined inductions with induction of $\sigma$ and
its translate. All four identifications intertwine the group action.
Denote the image inclusions in these coordinates by $i$ and $i'$.

The condition on the two columns is
$$
 f(1)=h(1)\quad\Longrightarrow\quad (if)(1)=(i'h)(1)
$$
for every pair of maximal sections. This is equivalent to existence of a
unique injective $L$-intertwiner $j$ from $\pi$ to the normalized induction
of $\sigma$ inside $L$ with
$$
 (if)(x)=(j(f(x)))(1),\qquad (i'h)(x)=(j(h(x)))(1)
$$
for every $x$ in the ambient group. The map $v\mapsto (jv)(1)$ on
values can have a kernel. The injectivity hypothesis used here is the
one on the image inclusion of the column in `Fiber`.
