# A square of fixed centers

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.12(1)–(2), pp. 230–231, and II.1.14(4)–(6), pp. 236–237,
compare the kernels of maps between quotients of centers.

`DescentCenters` stores the eight groups in a common commutative torus `T`.
Unprimed letters denote the original fixed centers intersected with the
connected fixed torus of II.1.12(1), primed letters the endoscopic fixed
centers. For instance $G$ here denotes the intersection used in the
denominator of the map (1). The data concern a pair of elliptic parameters
with the indicated inclusions. The joins $M G'=M'$, $M L=R$ and $R L'=R'$
express the three surjectivities used in the count. In the application
$M L=R$ uses complementarity and the description of the fixed components.
The structure takes these group relations as input.

`projection` is the map $p_2:M/G\to R/L$ in these coordinates. Its Lean
domain uses the equal subgroups $M\cap R$ and $G\cap L$. The quantity
`weight` is $X$ of (4), the endoscopic coefficient divided by
$[M'\cap L':G']$. The groups themselves may be infinite.
