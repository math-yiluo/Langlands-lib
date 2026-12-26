# Global data and the parameter fibre of MW VII.6.4

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VII.6.4, printed pp. 837–844, especially the map on p. 838, the three
conditions and proposition on p. 839, and (2)–(4) on pp. 841–843.

`DescentFibreStatement` compares the datum component in one common torus
diagram with the fibre in `DescentParameters`. For a triplet $X$ over a number
field and finite $V$, `Presented` contains a global endoscopic datum for $X$,
a presentation $(t,s)$, unramifiedness outside $V$ and the first condition
$\pi(p(s))=s_0$. Here $q,p$ denote the two coordinate quotients. `related`
allows any conjugator in the full torus in the sense of global equivalence.
The quotient identifies changes of presentation, including those involving
different representatives of the prescribed local central classes.

The equivalence sends the class of this datum to $[(q\circ t,p(s))]$ in
`DescentChart.Parameters`. Its target `condition` is the fibre

$$p_1(z)=s_0,\qquad p_2(z)=[a]_{\rm loc},\qquad
\mathrm{res}_{I_v}(z)\in\operatorname{im}(\phi_v)\quad(v\notin V\text{ finite}).$$

The statement gives the values of all four kinds of maps on representatives.
The first projects the second coordinate, the second uses
$(1-\theta)t(w)\,s\,\sigma_w(s)^{-1}$ modulo local central coboundaries,
and restriction uses the actual local Weil inertia map. The covering map
$\phi_v$ sends a fixed class to the projected local pair of `DescentRestriction`.
The local ambient quotients serve only to test these conditions.

`Model` specifies the centre coordinates, projection killing the differential,
continuity of the induced differential, closed dual, semisimplicity and maximal
fixed torus on the first fibre, lifting of degree-one classes, and the inertia
and fixed-point covering diagrams. `DescentEdgesStatement`,
`DescentRestrictionStatement`, `DescentForwardStatement`,
`DescentRealizationStatement`, `DescentSectionStatement`,
`DescentInertiaStatement` and `DescentChartStatement` are explicit premises.

Passing from these presented data to MW's triples in $J(H)$ also requires the
root and stable-parameter comparisons, identification of the geometric
projection with $\pi$, ellipticity and relevance. Those identifications and
the construction of the common diagram are outside this assertion.
