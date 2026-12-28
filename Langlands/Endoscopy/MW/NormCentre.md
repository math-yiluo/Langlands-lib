# The central map of a norm chart

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.1.6–8, pp. 9–12, construct the endoscopic twisted space by
extending the twisted centre along the map induced by the quotient torus.
`NormCentreStatement` gives this step on geometric points for a supplied
`SimultaneousTransfer.NormChart`. The groups are affine over $F$, the source
locally of finite type, and the chart is over an algebraically closed extension
$k/F$. The source twist comes from $F$. The target twist used as a coordinate
in the chart may be defined just over $k$.

Write $i,j$ for the pinned torus inclusions and $f$ for the chart's torus map.
The first conclusion extracts `NormCentre.CarriesTori` from the full
`TwistedTransferFactor.CarriesDiagram` for a chart carried into itself.
For automorphisms $g,h$ of the geometric point groups the extracted condition
says that there are $x,y$ such that for each $t$ some $s$ satisfies
$$
 g(i(t))=x^{-1}i(s)x,\qquad h(j(f(t)))=y^{-1}j(f(s))y.
$$
This allows a Weyl correction as in I.1.6 and involves no choice of a rational
origin. The second conclusion assumes this condition for every pair of
coefficient actions associated to the same $\sigma\in\operatorname{Aut}_F(k)$,
and `RootCentre.PullsRoots` for $f$. The latter is the integral consequence
of the orbit sums in I.1.6.

There is a unique homomorphism $c:Z(G(k))\to Z(H(k))$ with the listed
properties. It restricts $f$ in the sense $c(i(t))=j(f(t))$ for central $i(t)$,
is invariant under the source twist and commutes with the coefficient
actions. Moreover `NormCentre.Translates` says that a geometric pair matches
in the chart if and only if its translate by $(c(z),z)$ matches. This is the
compatibility with the central identifications in the class description of
I.1.8. Finally there exists an `EndoscopicSpace` induced by $c$, with the
coinvariant map, geometric actions and descent specified by `IsInduced`.
Uniqueness concerns $c$ alone. Neither existence of a fixed point of this
space nor construction of the input chart from dual data is asserted.
