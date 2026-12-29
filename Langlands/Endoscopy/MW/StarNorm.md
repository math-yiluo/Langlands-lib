# From the star actions to the geometric norm square

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.1.5, p. 9, compare the pinned torus map $\xi$ with its Galois
translates by means of Weyl elements invariant under the twist. This
statement gives the pointwise implication needed for descent of the
geometric norm. It does not require a choice of a cocycle.

Let $k/F$ have $k$ algebraically closed of characteristic zero. Take two
affine groups locally of finite type over $F$, Galois pinning data $d,d'$,
and a lattice norm $L$ for their geometric pinnings and a twist defined
over $F$. Write $f$ for its character map. For a field automorphism
$\sigma$ over $F$, `CorrectsStar` requires a source Weyl element $w$
whose root permutation commutes with that of the pinned twist and for
which
$$
 w\,\sigma_G^* f(\chi)=f(\sigma_H^*\chi)
$$
for every target character $\chi$. The two stars denote the based Galois
actions. The Weyl action on characters uses inverse pullback.

`StarNormStatement` deduces `SpaceNorm.GaloisSquare` for the chart
constructed from $L$. In particular, one can correct scalar Galois
conjugation on the source by an inner correction of the pinning followed
by an element stabilizing the twisted origin. The resulting image of each
torus point maps under $\xi$ to the Galois conjugate of its image up to
one fixed target conjugation, independent of the point.
