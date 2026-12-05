# Regular deformation of a non-elliptic Harris point

Module `Langlands.Shimura.PEL.HarrisNonEllipticDeformation`.

Let \(\gamma\) be a non-elliptic semisimple Harris point with multiplier
\(c\). At the distinguished real place, the Hermitian form has signature
\((n-1,1)\). A choice of eigenbases gives `NonEllipticFrame D C γ` by
`nonempty_nonEllipticFrame`. In the distinguished frame, the eigenvalues
with squared modulus different from \(c\) form a single pair on two
isotropic lines that pair with each other. The other eigenlines have
positive norm. The forms at the remaining real places are definite.
The construction uses `exists_similitudeFrame` and
`exists_hyperbolic_partner` for the Gram matrices in these coordinates.

The matrix realization of the Harris group lifts placewise unitary
matrices to the norm-one group by `unitaryPoint`. The deformation
`F₀.deformed s` multiplies \(\gamma\) by this lift for the diagonal
rotation that acts by \(\exp(is(j+1))\) on each self-paired eigenline indexed
by \(j\) and fixes the two isotropic eigenlines. In particular
`rotation_zero` gives the original point at zero. The multiplier, and
hence the test function `orbitalTest`, stays fixed. The normalized points
are continuous in \(s\) by `normalized_deformed` and `continuous_rotation`.
Distinct rotation speeds separate the initially repeated eigenvalues
for all sufficiently small \(s>0\). The isotropic pair preserves
non-ellipticity for every \(s\).

Commuting with the normalized point is equivalent to commuting with its
placewise matrices. At parameters with simple spectra, this is equivalent
to being diagonal in the fixed frames. Thus `sliceCentralizer_deformed_eq`
identifies the centralizers at these parameters, and
`sliceCentralizer_deformed_le` embeds the common centralizer in the
centralizer at zero. The point `F₀.splitPoint r` acts by \(r,r^{-1}\) on the
isotropic pair and by \(1\) on the other eigenlines. It belongs to every
deformed centralizer, and `sliceCentralizer_le_splitPoint` shows that it
commutes with the whole centralizer of \(\gamma\), since the paired
eigenvalues at zero are simple.

The module also proves compactness of closed, matrix-bounded subsets of
the norm-one group. The adjoint and the multiplier bound control the
inverse matrices, and the matrix algebra equivalence then controls both
coordinates of the ambient algebra unit.

This deformation uses the Harris signatures and the placewise matrix
realization of `HarrisKottwitzMatrixRealization` to approach the
non-elliptic semisimple points in the vanishing statement associated to
Kottwitz's Lemma 3.1. The source of the vanishing problem is recorded in
`HarrisNonEllipticVanishing`.
