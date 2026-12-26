# Jacobian of the radical displacement normalized at the full fixer of a position

`FixerJacobianStatement` is the change of variables from (7) to (8) in
J.-L. Waldspurger, *Endoscopie et changement de caractéristique. Intégrales
orbitales pondérées*, §5.3, p. 1790, for the measures used in
`RadicalMeasureStatement`, stated for one chart and one cocharacter.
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

Let $du$ be a Haar measure on $U(F)$ for which
$\{b\in U(F) : u(b)\in K_v\}$ has measure one, and let $dN$ be a Haar
measure on $\mathfrak u$ that gives $\mathfrak u\cap\mathfrak g_{v,0}$
measure one, where $\mathfrak g_{v,0}$ is `f.lattice v 0`. Let
$z\in\operatorname{Lie}(L)(F)$ have regular image: `C.RegularIn R` holds
for $l(z)$, so a geometric conjugate of it is a toral point on which no
root of $R$ vanishes. For $m\in L(F)$ put $Z=l(\operatorname{Ad}(m^{-1})z)$.
For every measurable $\varphi\colon\operatorname{Lie}(G)(F)\to[0,\infty]$,
\[
 \int_{U(F)}\varphi\bigl(\operatorname{Ad}(u(b)^{-1})Z-Z\bigr)\,du=
 \frac{\Delta^L(z)^{1/2}}{\Delta^G(l(z))^{1/2}}
 \int_{\mathfrak u}\varphi(n)\,dN .
\]
The square roots are `lieDiscriminantFactor` with the residue-normalized
absolute value. As in `ParahoricRadicalStatement` the ratio uses $z$
itself; it does not depend on $m$. The statement asserts only this
identity of integrals. That $b\mapsto\operatorname{Ad}(u(b)^{-1})Z-Z$ is a
bijection onto $\mathfrak u$, and that the normalizing set in $U(F)$ has
positive finite measure, are separate facts.

## Mathematical content

The map $b\mapsto\operatorname{Ad}(u(b)^{-1})Z-Z$ is triangular in
coordinates adapted to the weight filtration of $\nu$. Identify the group
coordinates with the Lie coordinates through the tangent space at the
identity: for $b=1+\varepsilon X$ with $X\in\mathfrak u$, the displacement
is $\operatorname{Ad}((1+\varepsilon X)^{-1})Z-Z=-\varepsilon[X,Z]
=\varepsilon[Z,X]$ to first order, so the linear term is
$\operatorname{ad}Z$ restricted to $\mathfrak u$. Hence the map pushes a
Haar measure of $U(F)$ to $|\det(\operatorname{ad}Z|_{\mathfrak u})|_F^{-1}$
times a Haar measure of $\mathfrak u$; in the Library this is the abstract
`Langlands.Endoscopy.Weighted.UnipotentPushforward.lintegral_comp_eq_of_chart`,
which needs coordinates in which the two normalizing sets correspond. The
factor $|\det(\operatorname{ad}Z|_{\mathfrak u})|_F^{-1}$ equals
$\Delta^L(z)^{1/2}/\Delta^G(l(z))^{1/2}$: the eigenvalues of
$\operatorname{ad}Z$ on $\mathfrak g/\mathfrak l$ come in opposite pairs
from $\mathfrak u$ and the opposite radical, so
$\Delta^G(l(z))=\Delta^L(z)\,|\det(\operatorname{ad}Z|_{\mathfrak u})|_F^{2}$.
For example, in $\mathrm{GL}_2$ with $b=1+xE_{12}$ and
$Z=\operatorname{diag}(\pi,0)$ for a uniformizer $\pi$, the displacement is
$\pi xE_{12}$, the absolute determinant is $q^{-1}$, and the ratio is
$1/q^{-1}=q$.

The specific content is the comparison of the two normalizations. By
Bruhat–Tits theory, $U(F)\cap K_v$ is the product of the filtration
subgroups at $v$ of the root subgroups in $U$, and the lattice
$\mathfrak u\cap\mathfrak g_{v,0}$ is the sum of the corresponding root
lattices, so the two normalized Haar measures correspond under root
coordinates. Waldspurger obtains the same comparison from the smooth model
of the parahoric: its integral points meet $U(F)$ in $U(F)\cap K_v$ and its
Lie algebra meets $\mathfrak u$ in $\mathfrak u\cap\mathfrak g_{v,0}$. For a
smooth integral model with an integral cocharacter, the change of variables
is `ParahoricRadicalStatement`, which the theorem
`Langlands.Endoscopy.Weighted.parahoricRadical` proves. This file states the
version for the full fixer and the depth-zero lattice and does not prove it.
