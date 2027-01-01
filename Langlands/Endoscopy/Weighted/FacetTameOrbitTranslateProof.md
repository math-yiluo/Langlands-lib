# A tame representative for a translated split filtration

`facetTameOrbitTranslate` proves `FacetTameOrbitTranslateStatement`.
Write $L_d$ for the space of vectors $Y$ for which $\operatorname{Ad}(a)Y$
satisfies the split bound at $v$ and depth $d$. Under the good characteristic,
rank, normalization and realization assumptions, a tame presentation of $L$
suffices to represent it using a group point fixed over the tame field and a
possibly different rational apartment point. The argument uses the presentation
only at depth zero. It requires no invariance of $L$ under the full Galois group.

Take a regular lift $X$ from `FacetOrbitRegular`, write $H$ for the vector
with coordinates $(X,0)$, and use the positive cocharacter of the pinning.
`Orbit.upper` applies `Chart.normalized_iwasawa` to factor
$a^{-1}=buc$ in chart notation, with $b$ toral, $u$ positive unipotent and
$c$ stabilizing the split bounds at $v$. The difference
$\operatorname{Ad}(u)H-H$ has strictly positive degrees by
`Chart.adjoint_sub_mem_above`. The torus scales each root line and preserves
$H$. Consequently $\operatorname{Ad}(bu)H$ has coordinates $(X,z)$ with
$z$ supported in positive degrees. It belongs to $L_0$ since
$a b u=c^{-1}$ and $H$ is integral.

`Orbit.fixed_upper` writes this vector as $H$ plus the sum over positive roots.
The summands' root vectors and $H$ are fixed over the tame field.
`Chart.HasTamePresentation.exists_tame_coefficients` replaces the coefficients
by tame ones while preserving the bound. Extending them by zero and using
Galois equivariance of the chart gives a vector $Y$ fixed over the tame field.
`Orbit.eliminate` supplies a group point $g$ fixed over that field with
$\operatorname{Ad}(g)Y=H$.

Now $\operatorname{Ad}(ag^{-1})H$ satisfies the split bound at depth zero.
`Orbit.RegularLift.detect` gives the same for every integral toral vector.
`facetToralDetection` yields a rational apartment point $w$ whose split bounds
at every depth agree with the bounds at $v$ after applying
$\operatorname{Ad}(ag^{-1})$. Evaluating on $\operatorname{Ad}(g)Z$ gives the
required equivalence for each $Z$ and each depth.
