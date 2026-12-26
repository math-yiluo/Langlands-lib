# Weighted integral at a common regular point

`Twisted.ArthurData.integral` is a hull calculation to compare with
the [equisingular integral](../../TraceFormula/Local/Equisingular.md) of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.2, pp. 185–186, with the convex hull convention of
[`arthurWeight`](../../Endoscopy/Weighted/ArthurWeight.md).
The common regular locus suffices for the application to vol. 2,
VIII.1.9(2), pp. 954–955 and VIII.4.4(4)–(5), pp. 976–977.

For a source Levi with chosen point $z$, the parabolics used for the
weight are precisely those in the rational enumeration with the given
Levi whose subgroup functor is preserved by $\operatorname{Ad}(z)$
in twisted coordinates. For each such parabolic take the negative
[Iwasawa height](../../Endoscopy/Weighted/LocalVertices.md) in valuation
units and apply the specified real linear map. Translate all these
vertices by the negative of one common base vertex. Their hull volume
multiplies the character-weighted restriction of the Schwartz–Bruhat
test on the quotient by the neutral centralizer. The quotient measure,
character and square root of the ambient discriminant use the source
normalization, including the zero convention for a character nontrivial
on the neutral stabilizer.

`TwistedArthurStatement` asserts that taking the chosen quotient
representative and translating the vertices gives the same volume as the
original vertices at any representative. It also asserts integrability
and linearity in the test.

The reference integral is [`Geometry.raw`](TwistedRows.md), which
applies `ParabolicHeights.semisimpleJ` on the common regular locus.
For equisingular data $H$, `D.HeightMatch H e c` identifies the base
compact subgroup with the integral subgroup of the model and the
parabolic subgroup functors with the twist-fixed list. It requires
the negative heights in $H$ to be the images of the projected vertices
of $D$ by $(\log q)e$ as sets, where $q$ is the residue cardinality and
$e$ is a real linear equivalence. The two volume forms satisfy
$dV_H=c\,e_*dV_D$ with $c>0$. In these coordinates the asserted formula is
$$
 H.\mathrm{raw}(p,f)=c(\log q)^{\dim_{\mathbb R}D.V}D.\mathrm{integral}(p,f).
$$

Whenever the ambient parameter factors on this locus through a map
pulling compact sets back to compact sets, a single compact set of Levi
parameters suffices for each test. Outside it the hull calculation and
the named integral for every matching chart vanish. Passing from this
regular parameter bound to a bound modulo Levi conjugacy requires
control of representatives. Compact weighted recursion is a separate
step in VIII.1.9.

These assertions allow arbitrary projections and additive Haar volumes.
For the normalization of II.1.2 the projection must include the change of
units to the relative twisted height and the volume must come from the
specified invariant form. The assertions do not construct that
normalization or identify the hull convention with the value of a
$(\widetilde G,\widetilde M)$-family at zero. The integral model and
Iwasawa coverings are inputs.
