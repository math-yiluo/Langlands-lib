# Equivariant simultaneous normalizations

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
111 (2010), p. 92, §5.2, equips the normalizing curve with an action of
the Weyl group and asks that its map to the cameral curve be equivariant.
The following formulation separates that step from construction of the
underlying moduli scheme. All names are in `Langlands.AlgebraicGeometry`.

Let $y:Y\to A$ carry a group action $\rho:W\to\operatorname{Aut}_A(Y)$.
For $a:S\to A$, `EquivariantNormalizationFamily ρ a` consists of a
`NormalizationFamily y a` with source $Z$ and a homomorphism
$W\to\operatorname{Aut}_S(Z)$ making $Z\to Y$ equivariant. As the map to
$S$ is invariant, this is precisely equivariance of $Z\to Y\times_A S$.

The relation `EquivariantNormalizationFamily.IsCartesian` requires a
cartesian identification in the sense of
`Langlands.AlgebraicGeometry.NormalizationModuli` which intertwines the
source actions. `IsUniversal` requires existence of pullbacks over all
base maps and a unique cartesian pair of maps to the universal family
for every equivariant object over every test scheme.

`EquivariantNormalizationStatement` asserts the following for finite $W$.
Suppose $p:B\to A$ is separated and $U$ is universal for the underlying
problem. Then there is a closed immersion $i:E\to B$ and a universal
equivariant normalization over $pi$. Its underlying normalization is the
pullback of $U$ along $i$.

This is a derived reduction for Proposition 5.2.1. Acting on the target of
a normalization gives a new normalization. The suggested closed subscheme
is the common equalizer of the corresponding classifying maps and the
identity of $B$. Separatedness places the diagonal in $B\times_A B$ as
a closed subscheme. Uniqueness of the cartesian identification in the
underlying moduli problem is important here, since the lifted actions
must satisfy the group law over arbitrary test schemes.
