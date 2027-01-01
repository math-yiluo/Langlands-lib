# Radical displacement at one completion

`LeviPlaceDisplacementStatement` is a derived input for the local measure
calculation in ordinary orbital induction. See Arthur, *A stable trace
formula I. General expansions*, §1, pp. 16–22, (1.4), (1.6) and (1.7).
It assumes `RationalRadicalConjugationStatement`,
`StronglyRegularRadicalStatement` and `RadicalDisplacementStatement`.

Fix a rational parabolic on a component of a global Levi embedding and
a place $s$. Write $r$ for `placeRadical`, the inclusion of the points
of its unipotent radical $U$ over the completion into the localized
ambient component. Let $x$ be a localized Levi point with strongly
regular ambient image $y$. Take a topological group automorphism
$\alpha$ of $U(F_s)$ with $r(\alpha u)=y^{-1}r(u)y$ for every $u$.

Then the map $d_\alpha(u)=\alpha(u)^{-1}u$ is bijective and there is a
unique `DisplacementVolume` factor $J$. Thus $J$ is finite and positive
and $J(d_\alpha)_*du=du$ for every Haar measure on $U(F_s)$. The
statement takes the automorphism as input and works at both finite and
infinite places.
