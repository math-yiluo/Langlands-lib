# Measures on the central covering charts

In Waldspurger, *À propos du lemme fondamental pondéré tordu* (2009),
§4.4, p. 144, the Lie algebra of a regular stabilizer splits as the
sum of the Lie algebra of the connected centre and that of the
stabilizer upstairs. The measure on the first summand comes from the
unramified centre. The measure on the second is chosen so that the
product gives the measure on the original Lie centralizer after
conjugation. This choice enters the quotient measure calculation on
p. 146 between (3) and (4).

`RationalLie.CoverReduction` and `CoverTorusMeasures` give sufficient
data for the hypotheses of `CentralProjection.normalizedHaar` in that
calculation. The former is shared across all classes and representatives.
It uses an actual central torus $Z$ in $G$, a morphism $i:H\to G$, and
reductive models for the centre and, in the application, for the two
groups. The torus is closed and its Lie image is the Lie centre.
`ModelReduction` realizes the integral subgroup, first congruence
subgroup and reduction of sections of a specified model in the smooth
coordinates of `CentralProjection.SmoothReduction`. The special fibres
in the residue isogeny are those of the three models. Its geometric
point map is the product of the two special fibre maps. The product on
rational points is required to satisfy `EtaleProductFibers` over the
valuation ring.

For $Y$ in the Lie algebra of $G$, $X$ in that of $H$, and a
representative $a$ in $G(F)$, the second structure records the
following local measure convention. Write $T=G(F)_Y$ and $S=H(F)_X$.
Use additive Haar measures on $\mathfrak z(F)$ and
$\ker(\operatorname{ad} X)$ in $\mathfrak h(F)$. Require local
exponential charts on these spaces valued in $Z(F)$ and $S$ that
satisfy the matrix series graph in $Z$ and $H$. They carry the
corresponding volumes of sufficiently small open neighbourhoods of
zero to hyperspecial Haar volume on $Z(F)$ and the chosen Haar volume
on $S$. A third chart, measured with the product of the two additive
measures and the chosen Haar measure on $T$, must agree on the common
domain with

$$ (b,c)\longmapsto a\bigl(z(\exp b)\,i(\exp c)\bigr)a^{-1}. $$

This is the local product convention for the given measures. Existence
of the charts, their volume properties and the geometric reduction data
are separate from the implication proved here.

`CoverReduction.normalized` constructs `NormalizedHaar` for the two
quotient measures. The volumes of the three integral groups are one by
`groupHaar_self`. The product is continuous by continuity of the
rational point maps. The centre commutes with the representative and
acts trivially by the adjoint action, so it lands in the required
stabilizer. Reductivity gives the smooth connected special fibres
needed for the count. Local compactness and second countability give
regularity on the closed stabilizers. The infinitesimal centralizer is
a closed kernel in finite dimensional coordinates, which gives the
sigma finiteness used for its additive Haar measure. The quotient
compatibilities come directly from the two `OrbitMeasure` structures.
The identification of $S$ with the stabilizer over the coset of $a$ is
an additional hypothesis of `normalizedHaar`, separate from the
normalization proved here.
