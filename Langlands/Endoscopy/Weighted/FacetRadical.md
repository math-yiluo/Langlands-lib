# The radical in apartment coordinates

In *Endoscopie et changement de caractéristique. Intégrales orbitales
pondérées*, §4.1, p. 1776, Waldspurger identifies the successive quotients
on the unipotent Lie algebra with intersections of the ambient grades
and the residual radical. These are the summation spaces for the finite
averages of §5.3, p. 1791. `Facet.RadicalSupportStatement` expresses the
identification of the image using the split coordinates of `Facet.Chart`
and the actual reduction `Chart.Coordinates.reduce`.

Fix a chart $C$ with root set $R$, a system of rational coordinates $f$,
a rational cocharacter $\nu$ of $C.G$, and an integral functional $w$ on
the character lattice. `C.InApartment ν w` requires that, over the separable
closure, each unit $u$ has a torus point $h$ satisfying
\[
 \nu(u)=C.\mathrm{point}(h),\qquad \chi(h)=u^{w(\chi)}
 \quad\text{for every character }\chi.
\]
Here $\chi$ acts through `C.L.weight` and `C.point` conjugates the pinned
torus inclusion by `C.g`. This puts the cocharacter in the torus used by
`C.expand`. For each $a\in R$ use the sign of the integer $w(\alpha_a)$
to distinguish positive from nonpositive weights.

`C.radicalLie ν` is the image of the tangent map of the dynamic unipotent
subgroup of $\nu$ in the rational Lie algebra. For transport data $t$,
position $v$ and depth $d$, `t.radical w v d` is the additive subgroup of
`t.grade v d` cut out by vanishing of the toral component and of the
components of all nonpositive roots.

Under `C.InApartment ν w` the statement has three conclusions.

1. A rational vector is in `C.radicalLie ν` precisely when its toral and
   nonpositive coordinates under $f$ vanish.
2. For any rational vector there is a vector in this radical with the same
   positive coordinates. Together with the first assertion this describes
   the rational projection onto the positive part.
3. Whenever the range of `f.leading v d` equals `t.grade v d`, the image
   by `f.reduce` of the depth lattice intersected with `C.radicalLie ν`
   equals `t.radical w v d`.

The rationale for projection is that the rational cocharacter gives a
weight decomposition over the ground field. On extending scalars the chart
identifies its positive part with the indicated root lines. Keeping those
coordinates preserves the depth bounds, so projecting an ambient lift
provides a radical lift. The kernel on the radical lattice is obtained by
restricting `Chart.Coordinates.reduce_zero_iff` to that lattice.
