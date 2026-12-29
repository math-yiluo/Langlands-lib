# Central representatives in a geometric chart of the Kostant torus

`Langlands.Ngo.KostantCentralRepresentativesStatement` assumes the split
geometric input `Langlands.Ngo.Local.GeometricArcCentreStatement` at the
universe of the pinning. The input gives central sections meeting the
components after reduction along an arc with a retraction to a geometric
point.

Work over a nonarchimedean local field $F$ with finite coefficient field
$k$ in its integers, in good characteristic for the based datum. Take a
pinned Kostant orbit with torus generic centralizer, integral parameter
and smooth affine centralizer along the Kostant section. Let $N$ be the
full section model with its specified torus comparison and let $M$ map
to it over the generic identity as the relative identity component, with
geometrically connected fibres. Choose an outer frame over the integers
of the inertia fixed field $U$, a cameral lift at the geometric generic
point and a lattice chart there for the restricted frame.

Every $U$-point integral for $N$ has a representative modulo the
$M$-integral subgroup which, after extension to the separable closure,
is a chart cocharacter $y$ evaluated at a finite order unit $\zeta$ of
$U$. For every root $\alpha$ one has
$\zeta^{\langle\alpha,y\rangle}=1$. Thus the representative satisfies
`HasCentralRepresentatives` in the chosen chart.

This is a conditional step in the component calculation used in Ngô
§§3.9 and 8.2.7. It is formulated over the algebraic unramified field.
The inertia action and the identification of the endoscopic parameter in
the same chart enter the subsequent character comparison.
