# The image of the complementary polynomial

`virtualFiniteFactor` proves `VirtualFiniteFactorStatement`. Write $y$ for
twisted Frobenius, $P$ for the minimal polynomial of $z$, and $PQ$ for
the minimal polynomial of $y$. Finiteness of the rational endomorphism
algebra gives integrality over the rationals. Since $P$ has positive
degree, $Q(y)$ is nonzero. It is killed by $P(y)$ and commutes with the
unit by centrality of genuine Frobenius.

Take the schematic image of a nonzero integral multiple of $Q(y)$.
Nonvanishing ensures that the image has nontrivial rational endomorphism
algebra. Apply `virtualStableImage` to restrict the prime-local unit.
Naturality of genuine Frobenius implies that the inclusion intertwines
the two twisted Frobenius maps, hence also their polynomial evaluations.

As in the image argument in `SimpleFrobeniusFactorProof`, a quasi-section
of the projection and a quasi-retraction of the inclusion allow cancellation
after rationalization. Thus $P$ kills twisted Frobenius on the image.
Irreducibility of $P$ gives equality of the two minimal polynomials.
