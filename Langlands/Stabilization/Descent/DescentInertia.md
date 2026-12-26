# Unramifiedness of the datum from an inertia lift

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VII.6.4, printed pp. 838–839 (coboundaries and restriction to inertia) and
pp. 842–843, assertion (4).

`DescentInertiaStatement` concerns a global endoscopic datum `G` for an actual
`GeometricCoefficients.Triplet` with twisted element $s\widehat\theta$ and
$u_w=(t(w)^{-1}r(w),w)$ in its subgroup. The conclusion is
`Triplet.UnramifiedOutside`, namely membership of $(1,w)$ in the localized
subgroup for every inertia element at every finite place outside $V$. This uses
the matrix convention with trivial ambient inertia coordinate there.

`InertiaCover` gives the maps $A\xrightarrow{j}C\xrightarrow{\pi}\widehat G$
modeling the torus in the simply connected cover and the covering map to the
dual group. The two actions of the twist are $\tau$ on $A$ and $\theta$ on
$C$. Connectedness of the fixed points of $\operatorname{Ad}(j(a))\theta$ is
an input. `InertiaLift` requires at each inertia element a twist-fixed lift $n$
of $r(w)$ inducing $\sigma$ on $A$ and a pair satisfying
$t'\tau(t')^{-1}=\sigma(s')s'^{-1}$. For some $x\in A$, put

$$t_{sc}=t'\sigma(x)x^{-1},\qquad s_{sc}=s'x\tau(x)^{-1}.$$

The comparisons are $s\in Z(\widehat G)\pi j(s_{sc})$ and
$t(w)^{-1}\pi j(t_{sc})\in T^{\widehat\theta,0}$. These require only the
pointwise lifts after eliminating the inertia action on the centre. Existence
of the lifts from the restriction of a cohomology class is a separate issue.

**Coordinate convention.** The second coordinate on p. 842 is printed with
$x_{sc}$ alone. The coboundary formula on p. 838 and the differential
$1-\widehat\theta$ on p. 839 give $x_{sc}\tau(x_{sc})^{-1}$, as used above.
With this choice the adjusted pair again satisfies the cocycle equation. Using
$x_{sc}$ alone would in general introduce the extra factor
$\sigma(\tau(x_{sc}))\tau(x_{sc})^{-1}$ on its right side.
