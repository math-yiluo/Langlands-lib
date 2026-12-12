# Independence of the Iwasawa coordinates for spherical Xi

`RealReductiveGroup.sphericalXi_eq_of_iwasawaCoordinates` identifies the
elementary spherical functions at spectral parameter zero obtained from two
Iwasawa coordinate systems of the same real reductive group. Both systems
use the group's specified maximal compact subgroup \(K\).

The proof derives compact conjugacy from `PositiveCartanChamber`. It maximizes
the involution trace pairing of the conjugate of the first regular split
direction with the second direction over \(K\). The trace maximum conditions
give commutation and a sign inequality on common eigenvectors. Regularity and
maximal abelianness identify the two split Lie algebras under this
conjugation. On positive root bases from `IwasawaPositiveRootBasis`, the sign
inequality, the involution reversing both eigenvalues, and regularity identify
the positive nilpotent Lie algebras.

The resulting linear equivalence on the nilpotent Lie algebras preserves the
trace of the restricted adjoint action. It therefore transports the half sum
of positive roots. Transporting the split and nilpotent factors in the
Iwasawa decomposition gives \(w_e(kx)=w_d(x)\) for the corresponding
Iwasawa weights. The weight integral formula from `SphericalFunctionProduct`
and left invariance of normalized Haar measure on \(K\) then give
\(\Xi_d(g)=\Xi_e(g)\).
