# Pinned regular classes in ordered packet coordinates

`PinnedChartStatement` relates the pinned orbit calculation of AGIKMS,
Appendix D.3, pp. 183–187, to the ordered product tests used in the
character expansion. The choice of connected components is relevant to
the convention of Remark 1.6.2 (3), pp. 22–23.

For a row with terms \(X_j\), points \(N_a\) indexed by the regular
germs and a nonzero scalar \(t\), `IncidentSlices` asks for an index
map \(J\) satisfying
\[
 N_a\in\overline{\{t^{2n}\operatorname{Ad}(g^{-1})X_j:
                 n\in\mathbb N,\ g\in G(F)\}}\quad\Longleftrightarrow\quad j=J(a).
\]
It also asks for `KernelRows.MassSlices` with this map. Each term must
have a nonzero complex frame mass \(m_j\) for the indicated Cartan and
centralizer measure. For arbitrary weights \(w_j\), weighting the row
by the Lie discriminant factors times \(m_j w_j\) must give regular
slices with coefficients \(w_{J(a)}\). This is the form of slice data
used to apply a matrix calculation such as `MatrixKernelSlicesStatement`.

Work over a \(p\)-adic field. Use one unitary additive character and a
self-dual field measure. Assume a `ClassicalTriple` with the source and
product forms identified with the kernel pairings, and three torus
actions. The epsilon factor is the source spectral Tate factor divided
by the product of the other two. Take a normed ultrametric algebraic
closure with continuous inclusion, an ordinary context with pinned
dual groups and trivial twist, auxiliary choices on every diagram,
ordinary geometry, compatible kernels and compact normalization.
Require `OrdinaryComparison` for the given data and for the identity
on the endoscopic group. Assume the group factor is absolute and
Whittaker normalized with this epsilon factor.

The conclusion gives ordinary geometric data with the same rows and
image and with `OrdinaryFinite`. Assume the two projections realize
the product on all schemes of points and their differentials give the
specified continuous linear equivalence. Require connected reductive
factors, compact normalization for their kernels, product group Haar
measure and the orthogonal sum identity for the pairings. Then the
factor kernels converge, all three families of points are regular, and
one can choose a factor index with nonempty source fibre and target
point in the Lie algebra of the pinned torus.

For this index, assume componentwise product action, right invariance
of the factor group measures and three exponential charts at zero.
Identify the groups with the connected components at a `TablePlace`.
Assume normalized orbital data realizing the ordered rows and component
rows. On tests supported on the specified components, transfer matching
must agree with ordered orbital matching for every source test and
every joint test on the product. Require the source identification to
transport the measure and action and to intertwine the charts on their
common domain.

One then obtains a source point \(x\) and diagram with \(z=x\), unit
lift and \(I=1\), and a rational vector \(Y_0\) on the simply connected
cover. Its extension is the sum of the opposite simple root vectors
normalized by the coroot brackets. Such vectors exist and every such
choice has this sum. Write \(\pi\) for the differential to the source.
Take three character germs whose dimensions equal the corresponding
orbit dimensions at \(x\) and the two projections. Suppose \(t^{2n}\)
tends to zero and the dilation radius has norm less than one.
Assume `IncidentSlices` for all three rows and that \(N_{a_0}\) is
rationally conjugate to \(\pi Y_0\) on the source.

Then `CalibratedTensorTests` holds for `chartMatches`, the table Haar
measure, the given factor group measures, the source Lie measure and
the product Lie measure. The function in the tensor tests has value
`normalizedNilpotentFactor forms.Δw forms.Δopp 1` at \(a_0\) for the
same Weil data satisfying `Kottwitz`. The construction of the slice
data, the two comparisons and the packet data remains separate.
