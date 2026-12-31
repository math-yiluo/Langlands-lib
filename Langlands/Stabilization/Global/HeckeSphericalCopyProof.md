# Transport of joint labels to an irreducible model

`heckeSphericalCopy` proves `HeckeSphericalCopyStatement`. Fix a part
$p$ in `D.parts q t c` and an action $\pi$ realizing its chosen copy.
Write $\rho$ for the canonical right action. Compose the isometric
equivalence in `Realizes` with the inclusion of the copy in the canonical
space to obtain an injective linear map $f$. Since $f$ preserves inner
products and $f(\pi(g)x)=\rho(g)f(x)$, norm preservation by $\rho(g)$
gives inner product preservation by $\pi(g)$.

Let $S$ contain all infinite places and have admissible finite part.
First identify the away kernel at $S$ with `awayPoints` at its finite part.
Injectivity of the product of the completion maps identifies triviality at
all infinite places with triviality of the infinite component. Agreement of
the prescribed levels off $S$ then identifies `B.unitSubgroup` with
`CanonicalSelectedTrace.outside`. Write $K$ for this subgroup. Its
underlying set is `B.outsideUnits`.

Equivariance and injectivity give $x$ fixed by $K$ if and only if $f(x)$
is fixed by $K$. By `le_isotypicPart` and `TraceTerm.part_model` the
chosen copy lies in $p$. Thus a nonzero fixed vector of $\pi$ gives one
in $p$, proving visibility. Conversely, if $p$ is visible, the coverage
clause of `D.Covers q t c` gives a label $a$ in the level fibre of $(t,c)$
whose `ordinaryParts` contain $p$. By `TraceTerm.part_model` this selects
the isotypic part of the chosen irreducible copy. The equivalence
`isotypicPart_mem_selectedParts_iff` on this copy gives a nonzero fixed
vector and the spherical character equation for every fixed vector there.
Surjectivity onto the copy pulls the nonzero fixed vector back to $\pi$.

Write $c_a$ for the spherical character of this label. For $g$ in the
away kernel, a finite transversal $s$ of $KgK/K$ and any $K$-fixed $x$
in the realization, linearity and equivariance give
$$
f\left(\sum_{b\in s}\pi(b)x\right)
=\sum_{b\in s}\rho(b)f(x)
=c_a(g)f(x)
=f(c_a(g)x).
$$
The middle equality uses the character equation on the chosen copy.
Injectivity of $f$ gives `HasSphericalCharacter` on the full realization.
