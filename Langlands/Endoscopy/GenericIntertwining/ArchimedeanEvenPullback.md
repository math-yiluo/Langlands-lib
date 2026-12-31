# Type D conjugation on archimedean Levi factors

This is a matrix calculation for the changes of Levi in AGIKMS, *Local
intertwining relations and co-tempered A-packets of classical groups*,
§1.7. It uses `evenLeviEquiv` for the special orthogonal group of dimension
$2(m+1)$, with the widened cuts of a flag of length at most $m$. The
hypothesis `Even.Corresponds B z a` on these cuts specifies the action of
$a$ on the GL blocks and requires all residual axes to be fixed, except
that the last one changes sign if $z\ne 0$. This includes a residual plane
when its axis stays in the residual factor. Permutations moving that axis
into the GL blocks require a completed flag chart.

`Even.ArchChart.representative` first uses the type D monomial matrix for
`changeLast z a`, which fixes the last axis, and then the middle reflection
if $z\ne 0$. This uses the split matrix for the reflection over either
archimedean field in the split case, and the anisotropic plane reflection
in the nonsplit real case. The construction uses the positivity hypothesis
of `specialFlag` and requires the involution on the field to be trivial in
the nonsplit case.

`evenTits_pullsBack` gives a continuous homomorphism between the connected
algebraic Levis on all their field points. It equals inverse conjugation by
this matrix on every element. In the two charts the target GL tuple
`B.act 1 (one_mul 1) x` pulls back to $x$, and the target residual element
pulls back by `residual`, the rank identification after applying
`epsilonTwist` if $z\ne 0$.

The proof adapts the middle block calculation of `TitsEvenActionCharts`
to `evenLeviEquiv`. For identity residual block, `gl_intertwine` transfers
`BC.ArchChart.conjugates` from the symplectic group using `matrix_delta`
and `delta_comm`. Subtracting that block matrix from the general Levi
matrix leaves the residual matrix minus the identity supported in the
middle. This difference is independent of subdivisions of the GL part.
`place_fixed` gives a single nonzero scalar on its support, so the
adjusted monomial matrix commutes with it. Finally
`reflection_conj_leviHom` gives the residual automorphism. Surjectivity of
`BlockMap.act` and both charts lets `PinnedBlocks.exists_conjugation`
restrict the resulting inverse conjugation to the full target Levi.
