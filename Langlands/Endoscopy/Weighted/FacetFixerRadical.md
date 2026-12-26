# Radical change of variables normalized at the full fixer of a position

`FixerRadicalStatement` is the change of variables from (7) to (8) in
J.-L. Waldspurger, *Endoscopie et changement de caractéristique. Intégrales
orbitales pondérées*, §5.3, p. 1790, for the measures used in
`RadicalMeasureStatement`. It is stated for one chart and one cocharacter.
Waldspurger normalizes with the smooth group scheme over $\mathcal O_F$
of the parahoric $L_{d,v'}$. Here the group is normalized by the full
fixer of a rational position and the Lie algebra by the depth-zero lattice
of the chart coordinates.

## Data and hypotheses

The hypotheses are the ones on residue characteristic and rank used
throughout the facet comparison: `WaldspurgerGood N (ringChar k)` and
$\operatorname{rank} X^*\le N$. Let $t$ be a transport on the roots $R$ and
$v$ a rational position for $t$ (`Transport.Position`). Let $C$ be a chart
that realizes $t$ (`Chart.Realizes`) and is normalized by a system of
words (`Chart.NormalizedBy`), with rational coordinates $f$. Write $G$ for
`C.G` and $K_v\subset G(F)$ for the elements fixing $v$ (`Chart.Fixes`):
they have height zero and preserve every lattice of the splitting filtration
at $v$.

Let $\nu$ be a rational cocharacter of $G$ in the apartment of $C$ for an
integral functional $w$ (`Chart.InApartment`). Let $l\colon L\to G$ represent
its centralizer and $u\colon U\to G$ its dynamic unipotent subgroup
(`SubgroupFunctor.IsRepresentedBy`). Write $\mathfrak u$ for
`C.radicalLie ν`, the image of the Lie algebra of the dynamic unipotent
subgroup. The topology on $U(F)$ is `rationalPointTopology` and the
measurable structure is the Borel one.

## Assertion

For every Haar measure $du$ on $U(F)$ the set
$\{b\in U(F) : u(b)\in K_v\}$ has positive measure. Suppose that this set has
measure one. Let $dN$ be a Haar measure on $\mathfrak u$ that gives
$\mathfrak u\cap\mathfrak g_{v,0}$ measure one, where
$\mathfrak g_{v,0}$ is `f.lattice v 0`. Let $z\in\operatorname{Lie}(L)(F)$
have regular image: `C.RegularIn R` holds for $l(z)$, so a geometric conjugate
of it is a toral point on which no root of $R$ vanishes. For
$m\in L(F)$ put $Z=l(\operatorname{Ad}(m^{-1})z)$ and
$N(b)=\operatorname{Ad}(u(b)^{-1})Z-Z$. Then $N$ is a continuous bijection
from $U(F)$ onto $\mathfrak u$. For every measurable
$\varphi\colon\operatorname{Lie}(G)(F)\to[0,\infty]$,
\[
 \int_{U(F)}\varphi(N(b))\,du=
 \frac{\Delta^L(z)^{1/2}}{\Delta^G(l(z))^{1/2}}
 \int_{\mathfrak u}\varphi(n)\,dN .
\]
The square roots are `lieDiscriminantFactor` with the residue-normalized
absolute value. As in `ParahoricRadicalStatement` the ratio uses $z$
itself. It does not depend on $m$.

## Mathematical content

The Jacobian of $N$ is $|\det(\operatorname{ad}Z)|_{\mathfrak u}|$. It
equals $\Delta^G(l(z))^{1/2}/\Delta^L(z)^{1/2}$ because the
eigenvalues of $\operatorname{ad}Z$ on $\mathfrak g/\mathfrak l$ come in
opposite pairs from $\mathfrak u$ and the opposite radical. The specific
content is the comparison of the two normalizations. By Bruhat–Tits
theory, $U(F)\cap K_v$ is the product of the filtration subgroups at $v$ of
the root subgroups in $U$. The lattice $\mathfrak u\cap\mathfrak g_{v,0}$ is
the sum of the corresponding root lattices, so the two normalized Haar
measures correspond under the root coordinates. Waldspurger obtains the same
comparison from the smooth model of the parahoric: there the two integral
subsets are its integral points and its Lie algebra.
`ParahoricRadicalStatement` states the change of variables for an arbitrary
smooth integral model with an integral cocharacter. This file states the
version for the full fixer and the depth-zero lattice and does not prove it.
