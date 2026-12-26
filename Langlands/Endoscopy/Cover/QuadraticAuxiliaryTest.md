# A single test for normalized auxiliary factors

For a quadratic extension $E/F$ with norm sign $\kappa$, write $\rho$
for `auxiliaryTwist hr`, the inverse of the first coordinate of $r$ on
$E^\times$. The function `scaledAuxiliaryTwist` is
$$
  y\longmapsto \kappa(t)L\rho(y).
$$
When $L^2=\kappa(-1)$, equality with a second such function detects
both $\kappa(t)L$ and the restriction character. Under `LocalClasses d`,
with non-norm parameters for both relative groups, continuous χ-data and
the square relation for both scalars, `scaledAuxiliaryTwist_iff_whittaker`
identifies this equality with equality of the Whittaker factors for any
common absolute value and either choice of a-data. The result follows
from `auxiliaryScalar_ext` and `auxiliaryWhittaker_eq_iff`.

Fix group and torus Haar measures with Borel measurable structures.
`exists_realWeilAuxiliaryTest` constructs one smooth compactly supported
real group test whose auxiliary transfer is the displayed function for
all additive parameters, pinning scales and continuous auxiliary cocycles
on the quadratic relative groups. Here $L$ is `realLambda`.
`exists_padicWeilAuxiliaryTest` gives one Schwartz–Bruhat group test for
any finite family of pairwise distinct nonsquare classes over a p-adic
field. For each member it works simultaneously for every nontrivial
additive character, pinning scale and continuous auxiliary cocycle, with
$L$ given by `padicLambda`. Both constructions preserve the regular
stable elliptic integrals and regular split orbital integrals of an
arbitrary starting test. Equality is stated for the underlying functions
of the respective twisted test spaces.

The argument starts with `exists_realTransfer_fixed_regular_iff` or
`exists_padicTransfers_fixed_regular_iff`. Prescribe constant ordinary
transfer equal to the normalization scalar $C=\kappa(1)L_0$ for a fixed
initial additive character. For any group test with two ordinary
transfers $g,g'$ for the same measures, the difference of the two rational
orbital integrals gives
$$
  \kappa(t)Lg'=\kappa(t')L'g
$$
on regular points. Continuity and density extend this identity to the
whole torus in `transfers_cross_mul`. Since $C\ne 0$, the prescribed test
therefore has constant ordinary transfer $\kappa(t')L'$ for every new
choice. Pullback by $y\mapsto y/\bar y$ and multiplication by $\rho(y)$
give the asserted auxiliary transfer.

This is an application of the elliptic transfer image theorems above to
the auxiliary factor of Langlands–Shelstad, *On the definition of transfer
factors*, §§1.1 and 3.5, with the comparison of Kaletha, *Covers of
reductive groups and functoriality*, §4.5, Proposition 4.5.1 and Remark
4.5.2. The simultaneous choice of the test follows from the explicit
normalization calculation for $\mathrm{SL}_2$.
