# Existence of nondegenerate limits of discrete series

For a connected linear real reductive group with compact Cartan subalgebra
\(\mathfrak t\), `NondegenerateLimitExistenceStatement` gives an irreducible
unitary limit of discrete series with prescribed singular data
\((\mathfrak t,\lambda,\Delta)\). The positive system \(\Delta\) makes
\(\lambda\) dominant. The form \(\lambda-\rho_\Delta\) is the differential of a
continuous character of the compact Cartan subgroup. Nondegeneracy requires
\(\lambda\) to pair nontrivially with each compact simple root of \(\Delta\).

Knapp, *Representation Theory of Semisimple Groups* (1986), Theorem 12.26
(a), (b), printed page 460, gives the irreducibility and nonvanishing criteria
for the representation obtained by tensoring and projecting to the
infinitesimal character at \(\lambda\). This is the construction specified by
`IsLimitOfDiscreteSeries`. Remark (2) and Corollary 12.27, printed page 461,
give the descent to the group under analytic integrality and the unitary
conclusion. The corollary uses \(\lambda+\rho_\Delta\). The two integrality
conditions are equivalent since \(2\rho_\Delta\) is a sum of root
differentials, which are differentials of Cartan characters.

`NondegenerateLimitExistenceRankOneStatement` specializes this existence
statement to groups with split rank at most one.
