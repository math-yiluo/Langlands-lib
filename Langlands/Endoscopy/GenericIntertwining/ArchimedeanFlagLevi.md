# Centralizers of block diagonal Lie algebras

This calculation addresses the group Levi in the block models for AGIKMS
§§1.1–1.3. A `FlagPair` has `HasScalarSplit` when every element of its
split part is diagonal and constant on each label block. Under this
condition `mem_levi_iff_of_scalar` identifies the Levi subgroup with the
block diagonal elements. Indeed, such elements commute with every split
direction, as is seen entrywise. Conversely the regular element is itself
a split direction. For monotone labels `mem_levi_iff_shape` expresses the
criterion in terms of `SelfDualBlocks.shape`.

A split element \(X\) commutes with every block diagonal Lie element.
Commuting with a diagonal Lie element kills the \((i,j)\)-entry of \(X\)
if the two diagonal values are different. Once \(X\) is diagonal, any
block diagonal Lie element with a nonzero \((i,j)\)-entry forces
\(X_{ii}=X_{jj}\). These two tests give `scalar_of_full_lie` by coordinate
projections and matrix units. `scalar_linear` uses the exponential unit
to prove full Lie membership for general linear groups.

For a monomial form `FormLie.split_diagonal` first uses the diagonal
weights \(\delta_i(k)-\delta_i(p(k))\), opposite on paired coordinates.
These separate any two distinct axes unless both are fixed. In that case
`FixedAxes` makes the two terms in the form equation equal by
self-adjointness, forcing the entry to vanish.

Under `Signs` the scalar automorphism is involutive, fixes the coefficients
and the ratios \(c_{p(i)}/c_i\) are constant. `paired_mem` substitutes
\[
  a c_j E_{ij}-\sigma(a)c_i E_{p(j),p(i)}
\]
into the form equation. The proof checks both supports, including their
possible coincidence. Opposite labels make this a block diagonal Lie
element whenever \(i,j\) have equal labels. For \(p(j)\ne i\) taking
\(a=1\) suffices to compare the diagonal values of \(X\). For distinct
paired indices with equal labels, the label must be zero. If there is a
third zero index, compare both entries through it. Otherwise `PlaneTest`
requires some \(a\) with \(a c_j\ne\sigma(a)c_i\), so the two terms at
\((i,j)\) do not cancel. These arguments give `FormLie.scalar`. The last
hypothesis matters for a split symmetric plane with equal coefficients
and trivial scalar automorphism.
