# Covariance, continuity and smoothness of the height vector of a cuspidal datum

Fix a number field \(F\) and a block shape of \(\mathrm{GL}_n\) with blocks of
sizes \(d_j + 1\) (`cuspidalDatumShape d hd`), with block parabolic \(P\) and
standard maximal compact subgroup \(K\) of \(\mathrm{GL}_n(\mathbb A)\). The
height vector `cuspidalDatumHeight d hd g` is defined by choosing a
factorization \(g = pk\) with \(p \in P(\mathbb A)\), \(k \in K\), and taking
the logarithms of the idelic norms of the determinants of the diagonal blocks
of \(p\). Write \(\mathrm{pr}\) for the projection
`cuspidalDatumCentreProjection d` along the central direction.

## Covariance

- `parabolicHeight p` is the height vector of \(p \in P(\mathbb A)\), namely
  \(j \mapsto \log |\det m_j(p)|_{\mathbb A}\). It is additive
  (`parabolicHeight_mul`).
- `blockDeterminantNorm_eq_one_of_mem_standardCompact`: the block determinant
  norms are \(1\) on \(P(\mathbb A) \cap K\), since a continuous character to
  the positive reals is trivial on a compact group.
- `cuspidalDatumHeight_of_mul`: the height vector of \(pk\) with \(k \in K\) is
  `parabolicHeight p`, for every such factorization. Two factorizations differ
  by an element of \(P(\mathbb A) \cap K\).
- `cuspidalDatumHeight_mul_standardCompact`: \(H(gk) = H(g)\) for
  \(k \in K\).
- `cuspidalDatumHeight_parabolic_mul`: \(H(pg) = H_P(p) + H(g)\) for
  \(p \in P(\mathbb A)\).
- `cuspidalDatumCentreProjection_add`: \(\mathrm{pr}\) is additive.
- `cuspidalDatumHeightShift d hd a g` is the increment
  \(c_a(g) = \mathrm{pr}\,H(ga) - \mathrm{pr}\,H(g)\). By the two previous
  facts it is left invariant under \(P(\mathbb A)\)
  (`cuspidalDatumHeightShift_parabolic_mul`).

## Continuity

`continuous_cuspidalDatumHeight`: \(H\) is continuous. By
`cuspidalDatumHeight_adelicHomeomorph`, its coordinates are the Iwasawa
height of the standard parabolic of the block index, for the Iwasawa compact
`isIwasawaCompact_p_blockIndex`, evaluated at the block determinant characters.
That height is continuous (`IsIwasawaCompact.continuous_height`). Hence
\(c_a\) is continuous (`continuous_cuspidalDatumHeightShift`).

## Smoothness on archimedean slices

- `cuspidalDatumHeight_coordinate_mem_smoothFunctions`: for every finite adelic
  point \(b\) and every \(j\), \(x \mapsto H\bigl((x,b)\bigr)_j\) is smooth on
  the archimedean group (`ArchimedeanGL.smoothFunctions`). The proof uses three
  results. First, `GL_n` is smooth of relative dimension \(n^2\)
  (`smoothOfRelativeDimensionStatement`). Second, the complex pairings of the
  Iwasawa height for a maximal compact subgroup are smooth on archimedean
  slices (`hasSmoothHeightPairings_of_maximal`, with
  `standardCompactPoints_isMaximalCompact`); the pairing with
  \(1 \otimes \chi_j\) is the \(j\)-th coordinate. Third, the manifold
  smoothness of the group scheme points is the plot smoothness that
  `GeneralLinearGroupPoints.isPlotSmooth_iff_mem_smoothFunctions` identifies
  with `ArchimedeanGL.smoothFunctions`.
- `contMDiff_cuspidalDatumHeight_slice`: the slice
  \(x \mapsto H((x,b))\) is smooth as a map into \(\mathbb R^k\), in the
  matrix coordinates of the archimedean group.
- `heightShiftProfile_mem_smoothFunctions`: for a smooth
  \(\chi_0 : \mathbb R^k \to \mathbb C\), an adelic point \(a\) and a finite
  point \(b\), \(x \mapsto \chi_0\bigl(c_a((x,b))\bigr)\) is smooth on the
  archimedean group. Here \((x,b)a = (x a_\infty, b a_f)\), and right
  multiplication by \(a_\infty\) is smooth.

## Main statement

`CuspidalDatumHeightShiftRegularityStatement F d hd` collects the properties
of \(c_a\), for every adelic point \(a\):

- left invariance under \(P(\mathbb A)\);
- continuity;
- smoothness of \(x \mapsto \chi_0(c_a((x,b)))\) for every smooth \(\chi_0\)
  and every finite point \(b\).

`cuspidalDatumHeightShiftRegularity` proves it.

These are the properties of the height increment needed for weights of the
form \(\omega(g,\kappa) = w(\kappa)\, \chi_0(c_a(g\kappa))\) on
\(\mathrm{GL}_n(\mathbb A) \times K_\infty\), which average translated
sections of a cuspidal datum over the archimedean standard compact subgroup.
