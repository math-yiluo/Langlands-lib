# The Borel spectrum of GL₂

`standardPacketSpace` specializes the `parabolicSpectrum` of
`AdelicParabolicSpectrum` to a member of a standard parabolic family. It is the
closed span of the classes of relative wave packets on the canonical quotient.
The construction uses an Iwasawa compact subgroup for the family, a matrix
representation, smoothness and the adelic differential commutator.

`discrete_orthogonal_of_two_parabolics` treats families with exactly two
indices, minimal and full. It uses `spectralDecomposition` with a maximal
compact and a closed embedding. To see that the two packet spaces have dense
sum, the proof first writes each presented parabolic containing the minimal
one as a dynamic parabolic. Standard parabolic classification identifies its
image with the image at one of the two indices. Equal images give Weyl
conjugate Levi subgroups, hence equal packet spaces by association.

The full packet space is the discrete spectrum. A Weyl conjugation from the
minimal to the full presentation would make the embedding of the full Levi
factor through the minimal parabolic up to inner automorphism. Since that
Levi maps isomorphically to the group, the full index would then lie below
the minimal one. This contradicts distinctness. Orthogonality of nonassociate
packet spaces now applies. The intersection of their orthogonal complements
is zero by density, so the closed minimal packet space equals the orthogonal
complement of the discrete spectrum.

`discrete_orthogonal_eq_borel` applies this result to the diagonal torus and
upper triangular minimal parabolic of GL₂ over a number field, with the
standard compact subgroup and standard representation. The simple roots are
the image of the singleton set of adjacent pairs. Every subset is therefore
empty or full. The theorem uses a finite enumeration of the relative Weyl
group, smoothness and the differential commutator. It identifies the subspace
before choosing a spectral measure or a basis of inducing vectors.
