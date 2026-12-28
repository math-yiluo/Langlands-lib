# Galois action on the correspondence

`NormGaloisStatement` derives a geometric point version of the descent in
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.1.5–8, pp. 9–12. The torus map in that description is compatible
with the pinned actions up to a twisted Weyl correction. The contracted
product uses a separate action on the twisted centre. In particular one
cannot simply assume that a pair of geometric origins is rational.

Fix a norm chart over an algebraically closed extension $k/F$ of
characteristic zero, for affine groups over $F$ with locally finite type
source. Use $i,j$ for the two torus inclusions and $f$ for the torus map.
The source twist comes from $F$. For each $F$-automorphism $\sigma$ of $k$,
`SpaceNorm.GaloisSquare` requires points $v,w$ of the source group and $y$
of the target group. The point $v$ returns the conjugated pinning to the
source pinning. The point $w$ fixes the source chart origin by twisted
conjugacy. For every torus coordinate $t$ there must be some $s$ with
$$
 \sigma(i(t))=(wv)^{-1}i(s)(wv),\qquad
 \sigma(j(f(t)))=y^{-1}j(f(s))y.
$$
This is a sufficient transport hypothesis on representatives. It allows the
second source correction to implement a Weyl action and requires no cocycle
law on the chosen conjugators. It does not assert the existence of these
representatives for a given dual datum.

Then on any induced space $S$ the image of $b$ in `SpaceNorm.image` is
carried by $\sigma$ onto the image of $S.\mathrm{descent}(\sigma)b$.
The statement uses the actual descent on the target twisted space, with
no condition on the coefficient action of the target chart on its origin.

If in addition each target root pulls back to the integral source root
lattice, there exist a central restriction, an induced space and compatible
geometric coordinates together. They satisfy independence of the pinned
origin, comparison with KS matching, the preceding equivariance and, under
Weyl compatibility, the semisimple class and strong regularity properties
of `SpaceNorm.ClassMap`. For a Galois extension the fixed points are nonempty
exactly when they carry the compatible rational bitorsor of
`EndoscopicSpace.Restricts`. This allows an empty rational locus as in I.1.7.
