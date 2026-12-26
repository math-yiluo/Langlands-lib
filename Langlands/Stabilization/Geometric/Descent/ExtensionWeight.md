# Comparison of elliptic endoscopic weights

James Arthur, *A stable trace formula II. Global descent formulas*, §2,
pp. 20–21, equation (2.2), compares the elliptic endoscopic weights for
$G,G'$ and $\widetilde G,\widetilde G'$. `ExtensionWeight.coefficient`
proves this comparison for the Library's `arthurCoefficient` on two
ordinary global data. `ExtensionWeight.iota` gives it on the elliptic
classes of two global settings using realized representatives and
`Setting.coefficientIndependence`. The Weil groups may differ. The
ambient twist is trivial and the cocycles of the data need not be
literally equal to one.

## Diagram hypotheses

`DualCentreMap` gives the equivariant restriction of characters from the
endoscopic dual centre to the ambient one. The corresponding map on
complex points must preserve the matrix under the two evaluation maps.
`ExtensionWeight` uses two such maps, one for each datum, in the diagram

$$
\begin{array}{ccccccccc}
1&\to&Z(\widehat G)&\to&Z(\widehat{\widetilde G})&\to&\widehat C&\to&1\\
&&\downarrow&&\downarrow&&\Vert\\
1&\to&Z(\widehat {G'})&\to&Z(\widehat{\widetilde {G'}})&\to&\widehat C&\to&1 .
\end{array}
$$

The rows are `PermutationCentre` sequences on character modules, so
their arrows there run in the opposite direction. Both use the same
Galois module for the characters of $\widehat C$. The two squares must
commute. For the automorphisms the input is `OuterExtension`, an
injection with the dual subgroup and product conditions described in
that module. The result is conditional on these structural data. It
does not construct a correspondence of elliptic classes or a central
extension.

## Calculation

`DualCentreMap.index` uses `fixedCoordinates` to identify the relative
index of the two matrix fixed centres with the index of the image on
fixed characters. The matrix condition identifies membership in the
ambient subgroup in both directions. Working with that index allows
the argument to take place on full fixed centres.

Write $u,v$ for the horizontal injections of fixed centres and $f,g$
for the two vertical maps. If $v(y)=g(x)$, the projection of $x$ to
the common fixed torus is trivial. Hence $x=u(t)$ and injectivity of
$v$ gives $y=f(t)$. The converse follows from commutativity. This
proves `comap_range`. For `sup_range`, lift the torus coordinate of
any point of the lower middle group to a fixed point of the upper
middle group using `PermutationCentre.surjective`. Dividing by its
image leaves a point of $\operatorname{im} v$. Thus the images of
$v$ and $g$ generate the lower middle group. The subgroup index formula
gives `barred`, equality of the two barred centre orders.

`localization` applies `PermutationCentre.kernelOrder` to both rows.
This preserves the ratio $|\ker^1(F,Z(\widehat {G'}))|/
|\ker^1(F,Z(\widehat G))|$. The outer group factor agrees by
`OuterExtension.equiv`. For an untwisted ambient group the subgroup
`kappaG` is the neutral component of its fixed centre and has component
order one. Substituting these facts into the rational coefficient gives
(2.2) with the inverse barred centre order and inverse outer group
order. No measure rescaling enters this calculation.
