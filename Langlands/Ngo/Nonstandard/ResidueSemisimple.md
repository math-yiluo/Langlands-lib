# Semisimplicity of the residue action at a generic point

Consider a perverse sheaf $K$ with lisse cohomology on a scheme $U$ with
Noetherian underlying space. Choose a point $b$, a natural number $d$ and
a lisse monodromy functor. `genericResidueEquiv` identifies the associated
representation for the local system of $H^{-d}(K)$, restricted along the
[Galois homomorphism](GenericGalois.md) at $b$, with the
[residue representation](ResidueColumns.md) of the ordinary sheaf
$H^{-d}(K)$ at $b$. The equivariance follows by computing both actions
as pullback on sections using the [stalk comparison](ResidueMonodromy.md).

When $U$ is locally Noetherian, regular and irreducible and $b$ is generic,
`residueRepresentation_semisimple_iff` says that the residue representation
is semisimple exactly when the lisse monodromy representation is. Indeed
the Galois homomorphism is then surjective, so restriction preserves the
set of operators on the representation space.

Take an irreducible affine $U$ smooth of relative dimension $d$ and of
finite type over a finite or geometric field of characteristic different
from $\ell$. For simple $K$, `irreducible_ordinary_of_simple` transfers
irreducibility from the lisse sheaf in the
[description of the lisse heart](../../Geometry/Perverse/LisseHeartProof.md)
to $H^{-d}(K)$ via the ordinary cohomology of a complex in one degree.
With the regularity and Noetherian hypotheses above,
`residueRepresentation_semisimple_of_simple` now uses the regular
monodromy equivalence to obtain a simple representation and hence
semisimplicity at the generic point.

These are auxiliary results for the use of generic representations in
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.7, proof of
Proposition 7.7.4, pp. 129–131.
