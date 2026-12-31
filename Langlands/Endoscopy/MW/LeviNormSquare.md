# The geometric norm square for a Levi inclusion

`LeviNormSquareStatement` is a step in comparing the Levi and ambient
correspondences of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, I.3.1 and I.3.3, p. 60 following (1).
It passes from `NormSquare` on cocharacters to the geometric tori and
their points.

Work over a characteristic-zero field $F$ with the matrix charts of a
Levi space and its ambient group. Write $n$ and $m$ for the two norm
charts over $\overline F$, with target groups $J$ and $H$ over $F$.
The supplied pinning data use maximal tori and inclusions defined over
$F$. The chambers and root vectors may be geometric.

Assume the following compatibilities.

* The target cocharacter isomorphism $f$ and the adapted push on source
  cocharacters satisfy `NormSquare` for the two matrix norms.
* A geometric source torus isomorphism $s$ realizes this push.
* An $F$-homomorphism $i:J\to H$ carries each cocharacter of the pinned
  torus of $J$ to its image under $f$ in the pinned torus of $H$, after
  composition with the respective torus inclusions.

There is an isomorphism $r$ of the geometric target tori inducing $f$.
Writing $j=i_{\overline F}$, and $\iota_J,\iota_H$ for the target torus
inclusions, the conclusions are
$$
j\circ\iota_J=\iota_H\circ r,\qquad
r\circ\xi_n=\xi_m\circ s.
$$
Both identities hold as morphisms and are also stated on geometric
points. No comparison of the twisted origins is required for this step.
