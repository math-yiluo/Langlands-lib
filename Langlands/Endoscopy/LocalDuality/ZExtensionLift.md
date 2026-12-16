# Simultaneous lifting through a z-extension

`ZExtensionLiftStatement` assumes `RegularZExtensionStatement`. Let $G$ be a
connected reductive group over a field $F$ of arbitrary characteristic and let
$K$ be a separable closure. Given two classes in $H^1(F,G)$, there exists a
single z-extension $H\to G$ such that each class belongs to the image of
$H^1(F,H)$. Cohomology here means `SchemeH1`, the classes of cocycles on
$\operatorname{Gal}(K/F)$ with values in geometric points that admit a locally
constant representative. The map on classes is induced by the projection.
The choice of extension may depend on the two classes.

The origin is the lifting argument for an individual class in Kottwitz,
*Stable trace formula: elliptic singular terms* (1986), proof of Theorem 1.2,
p. 369. The field convention on p. 368 assumes characteristic zero. The
statement here is a separate reduction for simultaneous lifting without that
restriction. It is useful when comparing two classes via a single quotient
torus.

The intended reduction is to take a common finite Galois extension $E/F$
over which both cocycles descend and the auxiliary torus splits. For the
z-extension provided by the premise, the kernel $Z$ is split over $E$.
Hilbert 90 then allows lifts of the values in $G(E)$ to $H(E)$. The failure
of each such lift to be a cocycle is measured by a 2-cocycle with values in
$Z(E)$. The regular character basis identifies this module with products of
copies of the functions on $\operatorname{Gal}(E/F)$ with values in $E^\times$,
with translation of arguments and Galois action on values. Untwisting the
values gives coinduced modules, so these defects can be removed by
1-cochains. This file states the reduction.
