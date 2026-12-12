# Slope-zero germs for an extension of degree one

`CyclicInductionDegreeOneGermsStatement` gives the degree-one case of the
coefficient identity in Waldspurger (1991), VIII.1, at slope zero. The two
$p$-adic fields may have different universes. In positive matrix rank, take a
regular semisimple element $\gamma'$ of slope zero and its restriction
$\gamma$ in the given basis. Give both maximal compact subgroups volume one,
match the centralizer measures by pushforward and take compatible quotient
measures. For compact germ expansions at the two points with scaling unit one,
`cyclicInductionDegreeOneGerms` proves $\Delta(\gamma')g_\beta=g'_\beta$
for every partition of the rank. It assumes the norm-kernel condition and a
nonzero auxiliary element for the factor.

The algebra map in degree one is an isomorphism whose inverse is the norm.
Thus the norm kernel condition forces the character to be trivial. Restriction
acts entrywise by the inverse field isomorphism. The proof transports the
base expansion using `cyclicOrdinaryCompactGermTransport`. Injectivity of
pushforward along the closed centralizer inclusion identifies the transported
centralizer measure. Haar uniqueness and the compact volumes identify the
ambient measures, so quotient compatibility identifies the quotient measures.
`cyclicCompactGermUniqueness` now gives equality of the coefficients.

Reindexing the matrix preserves the Weyl discriminant, and the entrywise
map transports it by the norm. Regular semisimplicity gives a nonzero
discriminant, so the absolute-value factor is one. The resultant product is
empty and the auxiliary element lifts through the field isomorphism. Its
character value is one, completing the factor calculation.
