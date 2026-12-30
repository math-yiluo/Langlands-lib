# Tame parameters on a constrained motion fibre

Let $M$ be an origin model for a chart $C$ with split chart $S$. Write
$K=F^{\mathrm{sep}}$, $O$ for its valuation ring, $A=C.\mathrm{point}(a)$
and $B=C.\mathrm{point}(b)$ for two torus points. For an integral section
$r$ let $g_r$ be its geometric generic point. The hypotheses on $x$ say
that $BxA^{-1}$ is the generic point of an integral section reducing
to $z$, and that $x$ transports every pair in a
[relation $L$ on integral cocharacters](FacetMotionFibre.md).
For each pair $(\ell,\ell')$ this means that conjugation by $x$ sends
the value of $\ell$ at each $s\in K^\times$ to the value of $\ell'$ at
the same scalar.

## Smoothness of the transporter

`Chart.OriginModel.smooth_transporter` proves a
[smooth closed condition](FacetMotionSmooth.md) on the integral sections
$r$ for which $g_r$ transports every pair in $L$. This step works for an
arbitrary relation. By [finite detection](FacetMotionDetection.md) one
can test finitely many pairs at a common torsion unit $u$ of order
invertible in $O$. Lift their two lists of cocharacter values to integral
sections $a_i,b_i$ by `reducesPoint_direction`. The generic point map
is injective. Consequently the pairs commute and satisfy a common
power relation, since their generic points lie in the torus and are
cocharacter values at $u$. The equations $r a_i=b_i r$ are equivalent
to all the transport conditions, by injectivity in one direction and
finite detection in the other. Now apply `smooth_commuting`.

## Parameter image

Take the map [parameterPoint](FacetOriginParameterSections.md) for
the source shift $a$ and translation $AB^{-1}$. Since $A$ and $B$
commute, it sends the coordinates of $r$ to

$$
AB^{-1}(A^{-1}g_r A)=B^{-1}g_r A.
$$

Multiplication by the shifts on either side preserves all transport
equations because their cocharacter values are toral. Fix a section $s$
reducing to $z$. Congruence to $s$ on every regular function is equivalent
to equality of reductions by `OriginFibre.reduction_eq_iff` and the
special-fibre identification. Hence the image of this residue class in
the transporter consists exactly of the points with shifted reduction
$z$ satisfying all the transport equations. Now assume
`t.DirectionRelation L`. Both entries of every pair are fixed by the
transport weight maps, and every fixed cocharacter occurs on both sides
of the relation. Thus the cocharacters occurring as sources are exactly
the ones tested by the direction kernel. For the point $x$ above,
[same_motion_iff](FacetMotionKernel.md) identifies this set with

$$
\{y\mid x^{-1}y\in M.\mathrm{directionKernel}(t,a)\}.
$$

This proves `image_parameterPoint_transporter`.

## Applying the tangent test

`direction_parameters_of_detection` assumes Henselian parameter selection
and the [tame tangent test](FacetMotionParameters.md) for this translated
map at every integral section. Take $s$ with $g_s=BxA^{-1}$ and reduction
$z$. Its transporter condition follows from the one for $x$. Apply the
tangent test at $s$ with the smooth closed condition just proved and use
the image computation to obtain tame parameters on the coset.
