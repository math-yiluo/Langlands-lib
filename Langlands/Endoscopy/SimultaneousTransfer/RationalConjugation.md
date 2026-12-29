# Rational conjugation on a neutral centralizer

For a geometric group point $z$, `rationalConjDomain z` consists of those
$h\in G(F)$ for which $z h z^{-1}$, computed after scalar extension, comes
from an $F$-point. This auxiliary set allows one to compare rational
matching diagrams with different geometric conjugators in the setting of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, I.2.4
(pp. 34–35) and I.4.11(i) (pp. 95–96). The following local criterion is a
derived result.

Suppose $F$ is a nonarchimedean local field of characteristic zero,
$G$ is affine and `m` is a `RegularModel`. If the domain contains a
neighborhood of one in the rational neutral centralizer of `m`, then it
contains that entire subgroup (`RegularModel.rationalConjDomain_of_near`).

Pull the neighborhood back along the map from the identity component of
the centralizer to its image on points. On this neighborhood the two
geometric morphisms obtained by conjugating the inclusion by $z$ and by
$\sigma(z)$ agree for every Galois automorphism $\sigma$. The component
is a torus, hence smooth, integral and affine. `rationalLocalDensity`
gives Zariski density of an open neighborhood there. The projection from
the scalar extension is open, and `range_geometricRationalPoint`
identifies the inverse images of the sections. Thus the extended points
give a dense family. The source after base change is reduced by smoothness
and the target is separated, so `hom_ext_of_denseRationalPointFamily`
extends the equality. The conjugate of every rational point in the image
is therefore Galois fixed, and `TorusTransporter.exists_rationalExtend_of_fixed`
gives its descent.
