# Norm data at a rational point of the endoscopic space

`PointNormStatement` relates the contracted product of Mœglin and
Waldspurger, vol. 1, I.1.7–8, pp. 11–12, to `SimultaneousTransfer.NormData`.
It specializes the geometric comparison to a chosen rational origin.

Work over a field $F$ of characteristic zero, with affine group schemes
$G,H$ and $G$ locally of finite type. Let $\alpha$ be an automorphism of
$G$ of finite geometric outer order. Suppose a norm chart $N$ over
$\bar F$ for $\alpha$ and a geometric target twist satisfies Weyl
compatibility. Assume a homomorphism of geometric centres restricts the
chart's torus map and induces an endoscopic space $S$.

For each Galois-fixed $x$ of $S$, there is a rational twisted space
satisfying `S.Restricts`. There exist a geometrically inner automorphism
$\beta$ of $H$ over $F$ satisfying `S.AtPoint x` and norm data $D$ for
$\alpha,\beta$. In particular $D$ includes a nonzero ground-field value
of the moving determinant. `SpaceNorm.AtFixed` specifies the comparison.

* Write $x=[g,\bar e]$ using the original pinned source origin $e$ of
  $N$. The chart of $D$ is `rechart` with geometric target origin $g^{-1}$.
  This keeps both pinnings, the source twist and origin, and the torus map.
* For every geometric target group element $b$, the geometric class image
  in $D$ is the contracted-product image of $b x$. Equivariance of the
  latter image implies ordinary Galois equivariance in these coordinates.
* In any rational restriction, matching of $\delta,a$ means that the
  scalar extension of $a$ belongs to the image at $\delta x$. Relative
  regularity of $\delta$ means that this image contains a geometric point
  with a `RegularModel`. It does not require a rational representative of
  the source class.

The fixed point is an input. The assertion permits an empty rational
endoscopic space and assumes the geometric torus diagram and its Weyl
compatibility.
