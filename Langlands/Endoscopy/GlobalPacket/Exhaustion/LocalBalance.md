# Reciprocal normalizations from local identities

`LocalBalanceStatement` is a derived input for the proper spectral terms
in `ProperProducts`. It combines the two complementary products in
`StandardModel.PurePlaces.LocalForms.Products` with the extension of
linear identities from a dense span. The application is the comparison of
proper terms before identifying the discrete contribution in Arthur,
*The Endoscopic Classification of Representations*, Theorem 1.5.2,
pp. 45–46, and Mok, *Endoscopic Classification of Representations of
Quasi-Split Unitary Groups*, Theorem 2.5.2, pp. 34–35.

Fix the distinguished finite place and component forms that realize the
local products. For each component $x$ compare the operator functional
with the endoscopic functional at $s_\psi x$. At the distinguished place
assume proportionality with scalar $\alpha$ on all allowed local tests.
At the places away from it assume proportionality with scalars $\beta_j$
on the displayed local factors of each simultaneous test. The scalars
are one at all extra unramified places, and satisfy
$$
  \alpha \prod_{j\in S\sqcup A} \beta_j = 1
$$
on the auxiliary finite and archimedean places. These assumptions apply
to all components, including ones outside the image of the indexing map.

The complementary test space carries a supplied topology in which both
families of complementary linear functionals are continuous and the span
of the displayed complementary tests is dense. The conclusion is
`OccurrenceModel.BalancedFactors` on the two full spaces of factors. The
density and continuity requirements are explicit because algebraic
spanning by pure tests at infinity is not automatic.
