# Proof of tame conjugacy in the simply connected cover

`facetTameConjugacy` proves `FacetTameConjugacyStatement`. Write $K$ for the
separable closure of $F$. `TameConjugacy.exists_torus` descends the point image
of the chart to a rational maximal torus $s:S\to G$, with $G=C.G$. By
`TameConjugacy.common_splitting`, $S$ and the prescribed maximal torus
$a:T\to G$ split over an intermediate field $E$ inside the framed tame field.

The cover remains a simply connected derived cover after base change to $E$,
and the two base changed tori are maximal by `maximalTorusBaseChange`. Being
split, they are maximal split tori. Each represents its own centralizer by
`maximalTorusCentralizer`. Apply
`exists_cover_conjugacy_of_maximal_split_centralizers` with
`maximalSplitTorusConjugacy` and `simplyConnectedCentralizerProduct`. The range
witness gives an actual point $c\in J(E)$, and the conjugacy square has the form

$$
  \operatorname{Int}(d(\pi(c)))\circ s_E = a_E\circ e
$$

for an isomorphism $e:S_E\to T_E$.

`extendPoint` changes from rational sections after base change to coefficient
points and then extends coefficients along $E\hookrightarrow K$. Every
$\sigma$ fixing $E$ fixes the inclusion map, hence fixes the extended point
$x\in J(K)$. This applies to every $\sigma$ fixing the framed tame field.
Naturality gives the extended conjugator $d(\pi(x))$ in $G(K)$.

To compare point images, `conjugacy_points` evaluates the square on $K$-points
over $E$. The constant section associated to the conjugator evaluates to its
coefficient extension. Using $e$ and its inverse proves both image inclusions.
Replacing the image of $s$ by the original chart image and using
`Chart.rechart_point` gives the required equality with $a(T(K))$.
