# Common target coordinates for norm diagrams

`NormData.MatchCoordinates δ p` records a torus parameter $t$ and geometric
conjugators $x,y$ witnessing the two norm equations for a rational target
$\delta$ and a strongly regular rational source $p$. In the convention
of `TwistedSpace.conj`, $x$ carries the source chart point to $p$ by
$x^{-1}(\cdot)\alpha(x)$, and similarly for $y$ on the target. These are
auxiliary coordinates for comparing rational matches as in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, I.2.4
(pp. 34–35) and I.4.11(i) (pp. 95–96).

In characteristic zero, `withTarget` keeps $y$ when passing to another
matched pair $(\varepsilon,q)$ if $\varepsilon\delta^{-1}$ belongs to the
twisted centralizer of $\delta$. Transport this ratio to the target torus
using `NormFamily` and lift the resulting coordinate by surjectivity of
$\xi$. Translating the parameter gives a geometric match for $\varepsilon$
with the original $y$. The uniqueness of the geometric source class
(`normClass`) supplies the new source conjugator.

For a source centralizer element $u$ and a target $v$ related to it by
`CentralizerPair`, `centralizer` puts $x u x^{-1}$ in the source torus.
Its coordinate $s$ is fixed by the torus automorphism. By uniqueness in
`CentralizerPair` the corresponding coordinate of $y v y^{-1}$ is
$\xi(s)$. Thus if two diagrams with the same $y$ give the same $v$,
monicity of the target torus inclusion identifies their norm coordinates.
`difference` applies `mul_inv_mem_fixedKernel` to the two fixed lifts.
