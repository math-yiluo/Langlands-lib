# A dimension bound from weight pairs

`WeightPairsStatement` gives a linear algebra estimate for bounding
nilpotent orbit dimensions in the scaling argument of AGIKMS
(arXiv:2410.13504v3, Appendix D.3, pp. 183–184). It comes from counting
elementary tensors after choosing a basis of weight vectors.

Let $I$ be a finite set, $w:I\to\mathbf Z$, and suppose every $w_i$ has
an opposite among the weights. Assume two distinct indices have weights
in $\{0,1\}$. Over a field $F$ of characteristic zero, let $V$ be
finite-dimensional, $T:V\to M_I(F)$ linear, and $\varepsilon\in F$.
Suppose the image of $T$ contains
$$E_{ij}-\varepsilon E_{ji}\qquad(w_i+w_j\in\{0,1\}),$$
where $E_{ij}$ denotes a matrix unit. Then $|I|\le 2\dim V$, with
strict inequality when $\varepsilon=-1$. In particular this covers
alternating tensors for $\varepsilon=1$ and symmetric tensors for
$\varepsilon=-1$.
