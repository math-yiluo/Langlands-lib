# Signed block transport between completed split even orthogonal flags

For the changes of Levi in AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, §1.7, a split even orthogonal
Levi can have an entire GL product chart. In dimension $2(m+1)$,
`WingPullback.IsChart` specifies a chart on the cuts `c.finish`. Its
matrix is `wingMatrix` conjugated by the middle exchange when the
orientation is reversed. On the dual side the corresponding signed
orientation takes `wingLevel c` to the given level in the sense of
`Levi.Relative`.

The lemmas `special`, `full`, `otherSpecial`, and `otherFull` check both
orientations of the maximal isotropic completion in the special and full
groups. `plane` checks the chart of the original special orthogonal flag
with `c.last = m`, retaining `evenLevel c true` and reading the split
plane as a final GL block of width one. Here `Even.Chart.finish_pos`
identifies the two positive Levi root systems. The plane case concerns
the special orthogonal subgroup and does not include its extension by
the middle reflection.

`WingPullback.pullsBack` applies to any two of these charts over the same
archimedean field. Given a relative signed permutation $a$ of the levels,
it gives the signed block map for $u a t$, where $t$ is the source
orientation and $u$ is the target orientation. Inverse conjugation by
`EvenLift.splitLift` restricts to a continuous homomorphism of the
actual Levi groups. It satisfies `PinnedBlocks.PullsBackProduct`, so
applying it to the chart of the pinned target tuple recovers the source
chart element.

The proof composes relative permutations to pass to the first orientation.
`Even.Chart.exists_unique_block` applies there by realizing both completions
with real discriminant one and the positive root. The last cut is $m+1$,
forcing the residual sign to be zero. `Even.ArchChart.gl_intertwine` now
identifies the action on the whole product. The last-axis exchange
multiplies the pinned matrix on either side without a torus correction by
`RootChange.matrix_mul_swapLast` and `RootChange.swapLast_mul_matrix`.
Cancelling the exchanges gives the desired conjugation. Surjectivity
of the signed block action and the target chart supplies the restriction,
whose continuity follows from continuity of matrix conjugation.
