# Compact transport by the real centre

`CentralTransportStatement` supplies the compactness condition in
`OrbitalCentralTransformStatement` and `OrbitalStableProjectionStatement`.
The application is the central projection of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1 (2016), II.1.10 (4),
p. 214, used for auxiliary data in V.2.1 (6), pp. 496–497.

Let $G$ be connected reductive over $\mathbb R$ and $d:H\to G$ its derived
subgroup. Put $N=d(H(\mathbb R))$. For any closed subgroup $C$ of the real
points of the scheme centre and compact $K\subset G(\mathbb R)$, the set
of $c\in C$ with $cN\cap K\ne\varnothing$ is compact in $C$. For a closed
central inclusion $i:Z\to G$ the statement gives this both for the image
subgroup in the centre and for the parameters $z\in Z(\mathbb R)$ with
$i(z)N\cap K\ne\varnothing$. This includes the central torus of an auxiliary
extension.

This is a derived support assertion. For the adjoint quotient $q$ and the
quotient $p$ by the derived group, `isFinite_adjoint_cocenter` gives a finite
map $(q,p)$. The full set of central points in question is the preimage of
$\{1\}\times p(K)$ on real points, since the point kernel of $p$ is $N$.
Finiteness gives properness on real points by the bounds for roots of monic
polynomials in `AlgPoint.isProperMap_precomp_of_moduleFinite`. The two
restrictions use closed embeddings. No surjectivity of either quotient on
real points is required.
