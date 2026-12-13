# The strict spectrum of a normalized compression

For a compact open subgroup $K$, let $C_j$ denote the image of $Ka^jK$
in the quotient by the full center. `HasGeometricCellVolumes` means that
$\mu(C_j)=d^j C$ for a fixed positive finite $C$ and a natural number $d$.
`hasGeometricCellVolumes_of_weakContraction` deduces this from
`Jacquet.measure_centralCell` for a weak Iwahori contraction commuting
with the Levi. The hypotheses include factorization at $K$, uniqueness
of opposite radical, Levi and radical coordinates, and containment of
the center in the Levi. The index is multiplicative on weak contractions,
so the ratio is precisely the Iwahori index.

`hasStrictLocalSpectrum_of_geometricCellVolumes` is the compression version
of the estimate in `Jacquet.iwahoriIndex_mul_enorm_sq_lt_one`. Assume
$d>1$, square integrability modulo the center, and compatibility of
compression with powers. Distinct volumes force the cells to be disjoint,
since intersecting cells coincide. For any eigenvalue $z$ of the compression
scaled by $q$ with $|q|^2=d$, the same eigenvector has eigenvalue $z/q$
for the unscaled compression. The exact coefficient lemma
`Jacquet.exists_eigen_coefficient_of_compressedAction_eigenvector` supplies
a smooth coefficient taking values $(z/q)^j$ times a nonzero constant on
$a^j$. The cell estimate `Jacquet.weight_mul_enorm_sq_lt_one_of_memLp_cells`
then gives $d|z/q|^2<1$. Admissibility makes the fixed space finite dimensional,
so Cayley–Hamilton gives the required annihilating polynomial with all roots
in the open unit disk.
