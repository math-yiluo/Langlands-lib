# Weyl orbits and the conductor

Goresky–Kottwitz–MacPherson, *Codimensions of root valuation strata*,
Lemma 7.3.1, pp. 16–17, partition the generically regular arcs by
Weyl orbits of labels. Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §5.7, p. 102, identifies the conductor on each stratum.

`RootPartitionStatement` fixes a primitive rotation at level $|W|$.
An arc has nonzero discriminant precisely when it has a label $(w,m)$
using the induced rotations. Starting with one such label, all labels
on that arc are exactly
$$
(g^{-1}wg,\ i\mapsto m_{g i})\qquad (g\in W).
$$
This convention comes from precomposing the geometric lift with the
action of $g$ on functions. Conjugation preserves the order of $w$, so
the new orders still use the same denominator.

`StratumConductorStatement` says that for any cameral lift with free
orbit over such an arc, the codimension of the space fixed by the
whole monodromy image is the codimension of the space fixed by $w$.
Indeed the chosen rotation generates the finite monodromy image, and
changing the lift conjugates that image.
