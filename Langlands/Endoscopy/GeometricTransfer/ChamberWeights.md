# A common multiplier in homogeneous invariant coordinates

Let $w_i$ be finitely many positive integer degrees. On a product of copies
of a finite-dimensional real normed space $F$, put
$\delta_t(y)_i=t^{w_i}y_i$. For a base radius $c>0$ and $0<t\le 1$,
`RayJet.weightedBump` is the smooth function
$$
    m_{c,t}(y)= b(c^{-1}\delta_{t^{-1}}y)
$$
where $b$ is `unitBump` on the product. It vanishes for $\|y\|>tc$,
since $\|\delta_t y\|\le t\|y\|$ in the maximum norm. This places
its support in a fixed compact neighborhood for all sufficiently small $t$.

`Coordinates w q` means that $q$ is smooth, $q^{-1}(0)=\{0\}$ and
$q(tx)=\delta_t q(x)$ for $t>0$. If the source is finite-dimensional,
`Coordinates.shrinking` proves that $m_{c,t}\circ q$, as a family in $t$,
satisfies `Shrinking` with loss $i$ at order $i$ for every sufficiently
small positive $c$. Indeed the image of the unit sphere is compact and
misses zero. By contraction under $\delta_t$, the norm of $q(x)$ for
$\|x\|\ge 1$ exceeds every sufficiently small $c$. Thus
$x\mapsto b(c^{-1}q(x))$ is a compactly supported smooth function,
one near zero and zero for $\|x\|\ge 1$. Apply `shrinking_dilate` and
use homogeneity to identify the two families for positive $t$.

One can therefore take a common $c$ for finitely many such charts. The
pullbacks agree at points giving the same parameter, regardless of chart.
This is a sufficient analytic construction for the invariant cutoffs of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.5.2, pp. 121–124. The existence of these homogeneous coordinates
in a particular orbital parametrization remains a geometric hypothesis.
