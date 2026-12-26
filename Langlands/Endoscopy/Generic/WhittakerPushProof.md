# The two compact tests from Whittaker coordinates

`whittakerPush` proves `WhittakerPushStatement`. The doubling map $D$ on
the moving part is a linear equivalence, so $D(L)$ is a compact open
additive subgroup. Apply `whittakerLevel` with this lattice and the
inverse norm bound. Its conductor constant can be supplied to `chartPush`
before choosing the level or either set of coordinates. Shrink $t_nZ$
into the region of compatibility of the charts as well.

The ambient coordinates at such a level give a factored type $C$ with
the uniform conductor. On $H$ apply
`Tempered.WhittakerCoordinates.compactType` to the second set of data,
obtaining a factored type $c$ with a bracket chart. The image conditions
of the coordinates give the two subgroup shapes, since conjugation is
bijective and the second conjugator is the identity.

Write $x=\mathrm{Ad}(a)$. For $j\in K'$ one has $\iota(j)=e(0,z)$
with $z\in t_n Z$. Doubling the moving coordinate fixes $(0,z)$, so
$x(\iota j)\in K$. To compare characters, factor $j=up$ in $K'$ along
$U',Q'$. Both factors map into $K$ under $x\circ\iota$, with images in
$U,Q$ respectively. Thus the two character values at $x(\iota j)$ and
$j$ reduce to $\chi(x(\iota u))$ and $\chi'(u)$, which agree by the
assumed compatibility on the positive factors.

For $v\in t_n L$ we have $2v\in B_n$ by doubling the fixed coordinate
inside $L$ and then applying $D$. If $x(e(v))\in U$, the assumption
$q(v)=v$ allows the intertwiner test of `whittakerLevel`. Thus `chartPush`
applies, giving twist invariance, positivity and the tensor identity.

To retain the intertwiner test on all of $M$, recover the bracket chart
for $C$. Its deep comparison follows by factoring an arbitrary element
of $K$ and applying the positive comparison of the given coordinates.
Now `Tempered.bracketPhase` gives the required control on $q$-fixed
elements of $M$. The same theorem on the fixed group gives the common
phase, where pullback by conjugation by the identity leaves $c.f$ unchanged.
