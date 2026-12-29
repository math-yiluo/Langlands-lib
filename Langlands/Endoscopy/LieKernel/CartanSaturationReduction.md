# From saturation volume to normalized orbital integrals

`CartanSaturationReductionStatement` states the implication from
[`CartanSaturationStatement`](CartanSaturation.md) to
[`OrbitalLocalBoundStatement`](OrbitalLocalBound.md) for the rational
Lie algebra of a connected reductive group $G$ over a nonarchimedean
local field $F$ of characteristic zero.

The motivation is the measure decomposition on one Cartan in
`WeylConcrete.map_orbit_cartan`. Fix a regular point $x$ with Cartan
$T=\ker(\operatorname{ad}x)$, a kernel with coherent measures and a
Schwartz–Bruhat test $f$. For a regular $y$ with the same rational
stabilizer, let $S$ be the compact part of the fixed quotient where
$f(\operatorname{Ad}(g^{-1})y)\ne 0$. A sufficiently small open
neighbourhood $B$ of $y$ in $T$ has finite positive volume, constant
half-discriminant $\delta$ and the same adjoint kernel $T$ throughout.
By continuity and compactness, $B\times S$ maps inside the support of
$f$. The adjoint action fixes the Lie centre pointwise, so the image
lies in the saturation of $B$ as well.

The Weyl measure identity then bounds a fixed positive multiple of
$\delta^2\nu(B)\,\mathrm{vol}(S)$ by the ambient volume in this
intersection. The proposed estimate bounds that volume by
$C\delta\nu(B)$. Cancelling gives a uniform bound on
$\delta\,\mathrm{vol}(S)$ and hence on $|J(y,f)|$. This explains the
implication, including the use of the prescribed quotient measures and
why the resulting bound also covers neighbourhoods of singular points.
This module only states the implication.
