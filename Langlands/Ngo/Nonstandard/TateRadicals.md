# Recovering abelian quotient coordinates from radicals

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.1.4, uses a
polarization whose radical is the affine Tate subspace. The abelian
quotients enter the specialization in Lemma 7.7.5. The following
calculation uses a scalar-valued alternating coefficient pairing in the
chosen coordinates, as in `IsPolarizedResidueQuotient`.

`tateCoordinates_of_radical` considers a smooth connected commutative
group $G$ over an algebraically closed field of characteristic different
from $\ell$ and a geometric Chevalley quotient $a:G\to A$. Identify the
Tate space of $G$ with a space $W$ carrying a form $U$ whose pullback
is a Tate polarization. Given a surjection $q:W\to V$ whose kernel is
the radical of $U$, the theorem constructs an isomorphism from the Tate
space of $A$ to $V$ compatible with both quotient maps.

Indeed, `geometricChevalleyTate` gives surjectivity of the Tate map and
identifies its kernel with the image of the affine Tate space. The
polarization identifies that image with the radical of the transported
form. Surjectivity of the coordinate identification transfers the
radical condition back to $W$. With equal kernels, the two surjections
descend through each other. Their composites are identities by testing
on the original space.

`HasPolarizedTatePair` asks for a smooth group with geometrically
connected fibres, geometric Chevalley quotients at two points, and one
alternating coefficient pairing with the given geometric polarizations
and radical equalities. `HasPolarizedTatePair.chart` applies the
calculation to both geometric fibres. Given the surjections, full stalk
coordinates, residue compatibility and intermediate extension comparison,
it produces `HasPolarizedTateChart` with the required abelian quotient
coordinates.
